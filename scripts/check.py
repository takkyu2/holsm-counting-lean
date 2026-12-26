#!/usr/bin/env python3
"""Offline integrity, metadata, source, and manifest audit for holsm-counting-lean.

Does not invoke Lean or touch .lake/. Run from the repository root:
  python3 -B scripts/check.py --manifest
"""

import hashlib
import json
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)

AX = ["propext", "Classical.choice", "Quot.sound"]
PERSON = dict(name="Kou Misaki", github="takkyu2", orcid="0009-0002-7439-7066")
LICENSE_SHA = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"
TARGETS = [
    "Holsm.torus_orbit",
    "Holsm.torus_shell",
    "Holsm.orbit_smith",
    "Holsm.quotient_factors",
    "Holsm.Spin.orbit",
    "Holsm.Spin.spacing",
    "Holsm.Spin.state_response",
    "Holsm.Spin.state_shell",
    "Holsm.Spin.state_count",
    "Holsm.Spin.state_window",
    "Holsm.Spin.state_entropy",
    "Holsm.Spin.state_finite_pressure",
    "Holsm.Spin.equilibrium",
    "Holsm.Spin.variational_limit",
    "Holsm.Spin.state_pressure",
    "Holsm.Spin.state_equilibrium",
]
SUPPORT = list(map(Path, (
    ".github/workflows/palomar-preflight.yml",
    "CITATION.cff",
    "LICENSE",
    "comparator.json",
    "formalization.yaml",
    "lake-manifest.json",
    "lakefile.toml",
    "lean-toolchain",
    "scripts/audit.py",
    "scripts/bwrap-threads.sh",
    "scripts/check.py",
    "scripts/compare.sh",
    "scripts/environment.sh",
    "scripts/finite.py",
    "scripts/measure.py",
    "scripts/verify.sh",
)))
BAN = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|unsafe|"
    r"extern|run_cmd|implemented_by|partial|opaque)\b"
)
COMPILED = {".olean", ".ilean", ".so", ".pyc", ".dylib", ".ir", ".a", ".o", ".ndjson"}


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def read(path):
    return Path(path).read_text(encoding="utf-8")


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def strip_lean_comments(s: str) -> str:
    out = []
    i = 0
    n = len(s)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if s[i:i + 2] == "/-":
                depth += 1
                i += 2
            elif s[i:i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                i += 1
        elif in_str:
            out.append(s[i])
            if s[i] == "\\" and i + 1 < n:
                out.append(s[i + 1])
                i += 2
            elif s[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if s[i:i + 2] == "/-":
                depth = 1
                i += 2
            elif s[i:i + 2] == "--":
                while i < n and s[i] != "\n":
                    i += 1
            elif s[i] == '"':
                in_str = True
                out.append(s[i])
                i += 1
            else:
                out.append(s[i])
                i += 1
    require(depth == 0 and not in_str, "Unclosed comment or string in Lean source")
    return "".join(out)


def load_json(path):
    def unique(pairs):
        obj = dict(pairs)
        require(len(obj) == len(pairs), f"Duplicate JSON key in {path}")
        return obj
    return json.loads(read(path), object_pairs_hook=unique)


def manifest(files):
    return "".join(
        f"{digest(p.read_bytes())}  {p.as_posix()}\n"
        for p in sorted(files, key=lambda p: p.as_posix())
    )


def noncomment_manifest(lean_files):
    return "".join(
        f"{digest(strip_lean_comments(read(p)).encode('utf-8'))}  {p.as_posix()}\n"
        for p in sorted(lean_files, key=lambda p: p.as_posix())
    )


def release_files():
    for folder, dirs, names in os.walk("."):
        dirs[:] = sorted(d for d in dirs if d not in (".lake", ".git", "__pycache__"))
        for d in dirs:
            require(not Path(folder, d).is_symlink(), f"Directory symlink at {folder}/{d}")
        for name in sorted(names):
            if name in (".git", ".DS_Store"):
                continue
            p = Path(folder, name)
            require(
                p.is_file() and not p.is_symlink() and p.suffix not in COMPILED,
                f"Unexpected file type at {p}",
            )
            yield p


def audit():
    cfg = load_json("comparator.json")
    require(
        cfg == dict(
            challenge_module="Challenge",
            solution_module="Solution",
            theorem_names=TARGETS,
            permitted_axioms=AX,
        ),
        "Unexpected comparator.json configuration",
    )
    meta = load_json("formalization.yaml")
    project = meta["project"]
    require(
        meta["version"] == "v0.4"
        and project["license"] == "Apache-2.0"
        and project["authors"] == [PERSON]
        and project["responsible_maintainers"] == [PERSON["name"]]
        and 0 < len(project["name"]) <= 300
        and 0 < len(project["description"]) <= 10000,
        "Unexpected project metadata in formalization.yaml",
    )
    digits = PERSON["orcid"].replace("-", "")
    v = 0
    for ch in digits[:-1]:
        v = 2 * (v + int(ch)) % 11
    require((v + int(digits[-1])) % 11 == 1, "Invalid ORCID check digit")
    require(meta["repository"] == {"role": "substantive-development"}, "Unexpected repository role")
    proof, *refs = meta["sources"]
    require(
        proof["title"] == project["name"]
        and proof["authors"] == [PERSON]
        and proof["type"] == "original-proof"
        and proof["relationship"] == "other"
        and proof.get("note"),
        "Unexpected primary source in formalization.yaml",
    )
    require(
        len(refs) >= 4
        and all(
            r["relationship"] == "background"
            and r["type"] == "paper"
            and r["title"]
            and r["location"]
            and r["authors"]
            for r in refs
        ),
        "Unexpected background sources in formalization.yaml",
    )
    require(
        meta["classification"] == dict(arxiv=["math-ph", "cond-mat.stat-mech"], msc2020=["82B10", "82B20"])
        and meta["alignment"] == {"targets": TARGETS}
        and meta["status"]["sorry_count"] == 0
        and meta["status"]["sorry_in_definitions"] == 0
        and meta["status"]["axioms"] == AX
        and len(meta["status"]["main_results"]) == len(TARGETS)
        and [r["declaration"] for r in meta["status"]["main_results"]] == TARGETS,
        "Metadata alignment/status mismatch",
    )
    cff = read("CITATION.cff")
    require(
        f'title: "{project["name"]} (Lean 4 Formalization)"' in cff
        and 'affiliation: "Sakana AI"' in cff
        and 'repository-code: "https://github.com/takkyu2/holsm-counting-lean"' in cff
        and "license: Apache-2.0" in cff
        and f'https://orcid.org/{PERSON["orcid"]}' in cff,
        "CITATION.cff mismatch",
    )
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "Unexpected lean-toolchain")
    require(digest(Path("LICENSE").read_bytes()) == LICENSE_SHA, "LICENSE does not match verbatim Apache-2.0")

    release = set(release_files())
    total = sum(p.stat().st_size for p in release)
    lean = {p for p in release if p.suffix == ".lean"}
    require(total <= 500 * 2**20 and set(SUPPORT) <= release, "Missing support file or size cap exceeded")
    extra = release - lean - set(SUPPORT) - {Path("README.md"), Path(".gitignore")}
    require(all(p.parts[0] == "docs" for p in extra), f"Unexpected files outside docs/: {extra}")
    require(len(lean) == 294, f"Expected 294 Lean files, found {len(lean)}")

    src = {p.with_suffix("").as_posix().replace("/", "."): read(p) for p in lean}
    for m, b in src.items():
        require(b.startswith("module\n") and len(b.splitlines()) <= 10000, f"Header or line cap: {m}")
    ch = src["Challenge"]
    require(len(ch.splitlines()) <= 1000 and len(ch.encode("utf-8")) <= 100 * 1024, "Challenge.lean exceeds cap")
    require(ch.startswith(src["Holsm.Statement"]), "Challenge.lean does not start with Holsm/Statement.lean")

    imp = {m: re.findall(r"^(?:public )?import ([\w.]+)$", b, re.M) for m, b in src.items()}
    require(imp["Challenge"] == imp["Holsm.Statement"] == ["Mathlib"], "Unexpected Challenge/Statement imports")
    require(imp["Axioms"] == ["Solution"], "Unexpected Axioms.lean imports")
    seen, todo = set(), ["Solution"]
    while todo:
        name = todo.pop()
        if name in seen or name == "Mathlib":
            continue
        require(name == "Solution" or name.startswith("Holsm."), f"Unexpected import: {name}")
        seen.add(name)
        todo.extend(imp[name])
    require(seen == set(src) - {"Challenge", "Axioms"}, "Unreachable Lean module or Challenge dependency")

    slots = list(re.finditer(
        r"^private axiom spec_(\w+)([\s\S]*?)\n\n/-- ([^\n]*) -/\n"
        r"theorem \1\2 :=\n  spec_\1 [^\n]+$",
        ch,
        re.M,
    ))
    short_names = [t.split(".")[-1] for t in TARGETS]
    require([m[1] for m in slots] == short_names, "Challenge.lean slot mismatch")
    require(re.findall(r"^theorem (\w+)", ch, re.M) == short_names, "Challenge.lean theorem mismatch")
    require(len(slots) == ch.count("private axiom "), "Unexpected private axiom count in Challenge.lean")

    joined = "\n".join(src[m] for m in sorted(seen))
    for m in slots:
        require(joined.count("\ntheorem " + m[1] + m[2] + " :=") == 1, f"Proof signature mismatch: {m[1]}")
    for name, body in src.items():
        scan = re.sub(r"^private axiom spec_\w+ ", "", body, flags=re.M) if name == "Challenge" else body
        if name == "Axioms":
            scan = re.sub(r"^#print axioms \S+$", "", scan, flags=re.M)
        bad = BAN.search(scan)
        require(not bad, f"Prohibited token in {name}: {bad[0] if bad else ''}")

    ax_decls = re.findall(r"^#print axioms (\S+)$", src["Axioms"], re.M)
    require(len(ax_decls) == len(set(ax_decls)) and set(TARGETS) <= set(ax_decls), "Axioms.lean coverage mismatch")

    rows = manifest(lean | set(SUPPORT))
    lean_sha = digest(manifest(lean).encode("utf-8"))
    nc_sha = digest(noncomment_manifest(lean).encode("utf-8"))
    inputs_sha = digest(rows.encode("utf-8"))
    print(f"Package: {len(release)} files, {total} bytes. Lean: {len(lean)} files, max {max(len(b.splitlines()) for b in src.values())} lines.")
    print(f"Challenge: {len(ch.splitlines())} lines, {len(ch.encode('utf-8'))} bytes, {len(slots)} slots.")
    print(f"Solution: {len(seen)} modules, all reachable from Solution, independent of Challenge.")
    print(f"Non-comment Lean SHA256 {nc_sha}")
    print(f"Lean SHA256             {lean_sha}")
    print(f"Inputs SHA256           {inputs_sha}")
    return rows, lean_sha, nc_sha, inputs_sha, len(release), total


if __name__ == "__main__":
    rows, _, _, _, _, _ = audit()
    if sys.argv[1:] == ["--write-manifest"]:
        Path("docs/verification/sources.sha256").write_text(rows, encoding="utf-8")
        print("Wrote docs/verification/sources.sha256.")
    elif sys.argv[1:] == ["--manifest"]:
        require(
            rows.encode("utf-8") == Path("docs/verification/sources.sha256").read_bytes(),
            "Verification inputs differ from docs/verification/sources.sha256",
        )
        print("Manifest matches docs/verification/sources.sha256.")
    else:
        require(len(sys.argv) == 1, "usage: scripts/check.py [--manifest | --write-manifest]")
