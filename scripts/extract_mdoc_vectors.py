#!/usr/bin/env python3
"""Extract mdoc test vectors (validUntil, age_over_18) from longfellow-zk's mdoc_examples.h.

Usage: python -I scripts/extract_mdoc_vectors.py <mdoc_examples.h> <out_dir>
Requires: cbor2, cryptography. The input is untrusted data: it is only parsed with
regexes (never executed or included). Writes to <out_dir>:
  mdoc_age_vectors.txt, valid_until_vectors.txt  (1 line per example, space-separated, bytes hex)
Skipped examples and reasons go to stderr.

Terminology:
  mso       = COSE Sig_structure  84 "Signature1" bstr(protected) 40 bstr(payload)
              where payload = tag24(bstr(MSO)); this is the message the issuer signs (SHA-256, ECDSA P-256).
  challenge = device COSE Sig_structure over tag24(DeviceAuthentication).
All offsets are 0-based byte offsets into the stated byte string.
"""
import hashlib
import re
import sys

import cbor2
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.hazmat.primitives.asymmetric.utils import encode_dss_signature

DOC_TYPES = {"kMDLDocType": "org.iso.18013.5.1.mDL"}


def bstr(b):
    return cbor2.dumps(bytes(b))


def tstr(s):
    return cbor2.dumps(s)


def sig_structure(protected, payload):
    # ["Signature1", protected, h'', payload]
    return b"\x84" + tstr("Signature1") + bstr(protected) + b"\x40" + bstr(payload)


def verify_p256(x, y, msg, sig64):
    if len(sig64) != 64:
        return False
    r = int.from_bytes(sig64[:32], "big")
    s = int.from_bytes(sig64[32:], "big")
    try:
        pk = ec.EllipticCurvePublicNumbers(x, y, ec.SECP256R1()).public_key()
        pk.verify(encode_dss_signature(r, s), msg, ec.ECDSA(hashes.SHA256()))
        return True
    except (InvalidSignature, ValueError):
        return False


def find_unique(hay, needle):
    i = hay.find(needle)
    if i < 0 or hay.find(needle, i + 1) >= 0:
        return None
    return i


def parse_header(text):
    """Return list of dicts (idx, pkx, pky, transcript, now, doc_type, mdoc)."""
    start = text.index("mdoc_tests[]")
    body = text[start:]
    body = re.sub(r"//[^\n]*", "", body)  # strip line comments
    out = []
    # entries begin with "{" followed by StaticString(; split on the second StaticString pair
    pat = re.compile(
        r'StaticString\(\s*((?:"[^"]*"\s*)+)\)\s*,\s*'
        r'StaticString\(\s*((?:"[^"]*"\s*)+)\)\s*,\s*'
        r"\{([^{}]*)\}\s*,\s*(\d+)\s*,\s*"
        r'\(uint8_t\s*\*\)\s*"([^"]*)"\s*,\s*'
        r'(k\w+|"[^"]*")\s*,\s*(\d+)\s*,\s*'
        r"\{([^{}]*)\}",
        re.S,
    )
    def strs(s):
        return "".join(re.findall(r'"([^"]*)"', s))
    def hexarr(s):
        return bytes(int(t, 16) for t in re.findall(r"0x([0-9a-fA-F]{1,2})", s))
    for idx, m in enumerate(pat.finditer(body)):
        pkx, pky, tr, trn, now, dt, mn, md = m.groups()
        tr, md = hexarr(tr), hexarr(md)
        trn, mn = int(trn), int(mn)
        # the C arrays may list fewer initializers than the declared size (zero padding; the
        # declared mdoc_size is sometimes 1 more than the real CBOR length): keep listed bytes only
        assert len(tr) <= trn + 1 and len(md) <= mn, f"example {idx}: size mismatch"
        tr, md = tr[:trn], md[:mn]
        dt = DOC_TYPES.get(dt, dt.strip('"') if dt.startswith('"') else None)
        out.append(dict(idx=idx, pkx=int(strs(pkx), 16), pky=int(strs(pky), 16),
                        transcript=tr, now=now, doc_type=dt, mdoc=md))
    return out


def process(ex):
    """Return (record or None, reason)."""
    idx = ex["idx"]
    resp = cbor2.loads(ex["mdoc"])
    doc = resp["documents"][0]
    doc_type = doc["docType"]
    if ex["doc_type"] is not None and ex["doc_type"] != doc_type:
        return None, f"docType mismatch {ex['doc_type']} vs {doc_type}"
    isg = doc["issuerSigned"]
    prot, _unprot, payload, isig = isg["issuerAuth"]
    mso = sig_structure(prot, payload)
    if not verify_p256(ex["pkx"], ex["pky"], mso, isig):
        return None, "issuer signature does not verify"
    # payload = tag24(bstr(MSO))
    tag = cbor2.loads(payload)
    assert tag.tag == 24
    msod = cbor2.loads(tag.value)
    if msod.get("digestAlgorithm") != "SHA-256":
        return None, "digestAlgorithm != SHA-256"

    # device key
    dk = msod["deviceKeyInfo"]["deviceKey"]
    if set(dk.keys()) != {1, -1, -2, -3} or dk[1] != 2 or dk[-1] != 1:
        return None, f"unexpected COSE_Key {dk}"
    dkx, dky = dk[-2], dk[-3]
    dk_off = find_unique(mso, b"\x69deviceKey\xa4\x01\x02\x20\x01\x21\x58\x20")
    if dk_off is None:
        return None, "deviceKey window not found / non-canonical layout"
    dkx_off = dk_off + 10 + 8  # 0x69 + "deviceKey" (10) + a4 01 02 20 01 21 58 20 (8)
    if mso[dkx_off:dkx_off + 32] != dkx or mso[dkx_off + 32:dkx_off + 35] != b"\x22\x58\x20":
        return None, "deviceKey x/y layout unexpected"
    dky_off = dkx_off + 32 + 3
    if mso[dky_off:dky_off + 32] != dky:
        return None, "deviceKey y mismatch"

    # validUntil
    vu_key = b"\x6avalidUntil\xc0\x74"
    vu_off = find_unique(mso, vu_key)
    if vu_off is None:
        return None, "validUntil window not found"
    vu_iso_off = vu_off + len(vu_key)
    vu_iso = mso[vu_iso_off:vu_iso_off + 20].decode("ascii")
    if vu_iso != msod["validityInfo"]["validUntil"].strftime("%Y-%m-%dT%H:%M:%SZ"):
        return None, "validUntil text mismatch"

    # device signature
    dauth = doc["deviceSigned"]["deviceAuth"]["deviceSignature"]
    dprot, _dun, dpay, dsig = dauth
    if dpay is not None:
        return None, "device signature has attached payload"
    dev_ns = cbor2.dumps(doc["deviceSigned"]["nameSpaces"])
    da = b"\x84" + tstr("DeviceAuthentication") + ex["transcript"] + tstr(doc_type) + dev_ns
    da_bytes = b"\xd8\x18" + bstr(da)  # tag24(bstr(DeviceAuthentication))
    challenge = sig_structure(dprot, da_bytes)
    if not verify_p256(int.from_bytes(dkx, "big"), int.from_bytes(dky, "big"), challenge, dsig):
        return None, "device signature does not verify"

    # age_over_18 item
    item = None
    seen = []
    for ns, items in isg["nameSpaces"].items():
        for t in items:
            d = cbor2.loads(t.value)
            if d["elementIdentifier"] == "age_over_18":
                seen.append((ns, d["elementValue"]))
                if d["elementValue"] is True and item is None:
                    item = (ns, t.value, d)
    if not seen:
        return None, "no age_over_18"
    if item is None:
        return None, f"age_over_18 = {seen[0][1]} (not true)"
    ns, raw, d = item
    keys = list(d.keys())
    digest = hashlib.sha256(cbor2.dumps(cbor2.CBORTag(24, raw))).digest()
    did = d["digestID"]
    if msod["valueDigests"][ns].get(did) != digest:
        return None, "item digest != MSO valueDigests entry"
    did_enc = cbor2.dumps(did)
    dg_key = did_enc + b"\x58\x20" + digest
    dg_off = find_unique(mso, dg_key)
    if dg_off is None:
        return None, "digest entry not found uniquely in MSO"
    salt = d["random"]
    salt_off = find_unique(raw, b"\x66random" + bstr(salt)[:-len(salt)] + salt)
    eid_off = find_unique(raw, b"\x71elementIdentifier\x6bage_over_18")
    ev_key = b"\x6celementValue\xf5"
    ev_off = find_unique(raw, ev_key)
    if None in (salt_off, eid_off, ev_off):
        return None, "item layout windows not found"
    # offsets into raw: position of salt bytes, of the 0x6b header of "age_over_18", of the 0xf5 byte
    salt_pos = salt_off + 7 + (len(bstr(salt)) - len(salt))
    eid_pos = eid_off + 18
    ev_pos = ev_off + len(ev_key) - 1

    return dict(
        idx=idx, now=ex["now"], doc_type=doc_type, pkx=ex["pkx"], pky=ex["pky"], mso=mso,
        isig=isig, challenge=challenge, dsig=dsig, vu_iso=vu_iso, vu_off=vu_off,
        vu_iso_off=vu_iso_off, dk_off=dk_off, dkx_off=dkx_off, dky_off=dky_off,
        digest_id=did, dg_key_off=dg_off, dg_key_len=len(did_enc), digest=digest,
        ns=ns, order=",".join(keys), salt_len=len(salt), salt_pos=salt_pos,
        eid_pos=eid_pos, ev_pos=ev_pos, item=raw, ex=ex), ""


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    src, out_dir = sys.argv[1], sys.argv[2]
    with open(src, encoding="utf-8") as f:
        exs = parse_header(f.read())
    print(f"# parsed {len(exs)} examples", file=sys.stderr)
    recs = []
    for ex in exs:
        try:
            rec, why = process(ex)
        except Exception as e:  # malformed / unexpected structure
            rec, why = None, f"{type(e).__name__}: {e}"
        if rec is None:
            print(f"# {ex['idx']}: skipped: {why}", file=sys.stderr)
        else:
            recs.append(rec)

    age_cols = ("idx now doc_type issuer_pkx issuer_pky mso issuer_sig_rs challenge device_sig_rs "
                "off_valid_until off_device_key off_dk_x off_dk_y digest_id dg_key_off dg_key_len "
                "digest namespace item_key_order salt_len item_salt_off item_eid_off item_ev_off item").split()
    with open(f"{out_dir}/mdoc_age_vectors.txt", "w") as f:
        f.write("# " + " ".join(age_cols) + "\n")
        f.write("# idx=longfellow example index; now/valid ISO-8601 UTC; pk hex 32B; mso=Sig_structure hex;\n"
                "# offsets 0-based into mso (off_valid_until = 0x6a header of 'validUntil'; ISO text at +13 (20 B);\n"
                "# off_device_key = 0x69 header of 'deviceKey'; x,y 32 B at off_dk_x/off_dk_y;\n"
                "# digest 32 B at dg_key_off+dg_key_len+2); item_* offsets into item bytes\n"
                "# (item_salt_off=salt bytes, item_eid_off=0x6b header of age_over_18, item_ev_off=0xf5 byte).\n")
        for r in recs:
            f.write(" ".join(map(str, [
                r["idx"], r["now"], r["doc_type"], f"{r['pkx']:064x}", f"{r['pky']:064x}", r["mso"].hex(),
                r["isig"].hex(), r["challenge"].hex(), r["dsig"].hex(), r["vu_off"], r["dk_off"],
                r["dkx_off"], r["dky_off"], r["digest_id"], r["dg_key_off"], r["dg_key_len"],
                r["digest"].hex(), r["ns"], r["order"], r["salt_len"], r["salt_pos"], r["eid_pos"],
                r["ev_pos"], r["item"].hex()])) + "\n")

    # validUntil: all examples with a valid issuer signature and parseable validUntil (age_over_18 not needed)
    vu = []
    for ex in exs:
        try:
            r, _ = process_vu(ex)
        except Exception as e:
            r = None
            print(f"# {ex['idx']}: validUntil skipped: {type(e).__name__}: {e}", file=sys.stderr)
        if r:
            vu.append(r)
    with open(f"{out_dir}/valid_until_vectors.txt", "w") as f:
        f.write("# idx now validUntil now_le_validUntil mso off_valid_until\n")
        f.write("# mso = COSE Sig_structure hex; ISO text of validUntil at off_valid_until+13 (20 B)\n")
        for r in vu:
            f.write(" ".join(map(str, r)) + "\n")

    mmax = max((len(r["mso"]) for r in recs), default=0)
    print(f"# mdoc_age: {len(recs)} vectors, idx {[r['idx'] for r in recs]}, max m = {mmax} "
          f"({(mmax + 9 + 63) // 64} SHA blocks)", file=sys.stderr)
    if vu:
        vmax = max(len(r[4]) // 2 for r in vu)
        print(f"# valid_until: {len(vu)} vectors, idx {[r[0] for r in vu]}, max m = {vmax}", file=sys.stderr)


def process_vu(ex):
    resp = cbor2.loads(ex["mdoc"])
    doc = resp["documents"][0]
    prot, _u, payload, isig = doc["issuerSigned"]["issuerAuth"]
    mso = sig_structure(prot, payload)
    if not verify_p256(ex["pkx"], ex["pky"], mso, isig):
        print(f"# {ex['idx']}: validUntil skipped: issuer signature does not verify", file=sys.stderr)
        return None, ""
    key = b"\x6avalidUntil\xc0\x74"
    off = find_unique(mso, key)
    if off is None:
        print(f"# {ex['idx']}: validUntil skipped: window not found", file=sys.stderr)
        return None, ""
    iso = mso[off + len(key):off + len(key) + 20].decode("ascii")
    ok = int(ex["now"] <= iso)  # ISO-8601 UTC strings compare lexicographically
    return (ex["idx"], ex["now"], iso, ok, mso.hex(), off), ""


if __name__ == "__main__":
    main()
