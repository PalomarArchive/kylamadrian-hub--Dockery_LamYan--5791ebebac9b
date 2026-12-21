#!/usr/bin/env python3
"""Check the frozen files against frozen/frozen-manifest.json (file SHA-256 and one declaration
per file). Exit 1 on any mismatch."""
import hashlib, json, pathlib, sys

root = pathlib.Path(__file__).resolve().parent.parent / "frozen"
man = json.loads((root / "frozen-manifest.json").read_text(encoding="utf-8"))
bad = 0
listed = set()
for a in man["anchors"]:
    p = root / a["path"]
    listed.add(p)
    h = hashlib.sha256(p.read_bytes()).hexdigest()
    if h != a["file_sha256"]:
        print(f"MISMATCH {a['path']}: {h}")
        bad = 1
    if a["kind"] == "theorem":
        body = p.read_text(encoding="utf-8")
        sealed = "by sorry" not in body and "  sorry" not in body
        print(f"{a['export']}: {'sealed' if sealed else 'DRAFT_SORRY'}")
extra = set(root.rglob("*.lean")) - listed
for p in sorted(extra):
    print(f"UNLISTED {p.relative_to(root)}")
    bad = 1
print(f"{len(man['anchors'])} anchors, " + ("FAIL" if bad else "all hashes match"))
sys.exit(bad)
