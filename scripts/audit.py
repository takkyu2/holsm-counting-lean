"""Local checks of the standalone package against the installed Palomar tools.

No checkout, build or upload is performed here. Run from the package root.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

if not __debug__:
    raise RuntimeError("Assertions are required for the source audit")

ROOT = Path.cwd().resolve()
REF = Path(os.environ.get("PALOMAR", "/opt/palomar/PalomarSubmission")).resolve()
TOOLCHAIN = "leanprover/lean4:v4.36.0"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
LICENSE = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"
CON_RON = "ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de"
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
STANDARD = ["propext", "Classical.choice", "Quot.sound"]


def output(*cmd, cwd=ROOT, env=None):
    return subprocess.check_output(cmd, text=True, cwd=cwd, env=env).strip()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def api_module():
    sys.path.insert(0, str(REF))
    from scripts import verify_submission as api
    assert api.ROOT.resolve() == REF
    return api


def files():
    for top, dirs, names in os.walk(ROOT):
        dirs[:] = sorted(set(dirs) - {".git", ".lake"})
        for name in dirs + sorted(names):
            p = Path(top) / name
            assert not p.is_symlink(), p
            if name in names:
                assert p.is_file()
                assert p.suffix not in {
                    ".olean", ".ilean", ".so", ".pyc", ".dylib", ".ir", ".a", ".o", ".ndjson"
                }, p
                yield p.relative_to(ROOT).as_posix(), p


def fingerprint():
    tree = dict(files())
    inputs = sorted(name for name in tree if name.endswith(".lean") or name.startswith("scripts/")
                    or name in {"LICENSE", "lakefile.toml", "lean-toolchain", "lake-manifest.json",
                                "formalization.yaml", "comparator.json"})
    record = "".join(f"{digest(tree[n])}  {n}\n" for n in inputs)
    total = sum(p.stat().st_size for p in tree.values())
    print(f"checkout files={len(tree)} bytes={total} limit={500 * 1024**2}")
    assert 0 < total <= 500 * 1024**2
    print(f"proof, configuration and script inputs={len(inputs)} sha256={hashlib.sha256(record.encode()).hexdigest()}")
    return tree


def audit_sources(api, cfg):
    tree = fingerprint()
    result, errors = api.inspect_lean_sources(ROOT)
    assert not errors, errors
    src = {name[:-5].replace("/", "."): path.read_text() for name, path in tree.items()
           if path.suffix == ".lean"}
    assert result["files_checked"] == len(src)
    counts = {m: len(b.splitlines()) for m, b in src.items()}
    assert all(b.startswith("module\n") for b in src.values()) and max(counts.values()) <= 10000
    print(f"official Lean source check {result}, maximum={max(counts.values())}")
    ch = src["Challenge"]
    nbytes = len(ch.encode())
    assert counts["Challenge"] <= api.MAX_CHALLENGE_LINES and nbytes <= api.MAX_CHALLENGE_BYTES
    print(f"Challenge lines={counts['Challenge']} bytes={nbytes}")
    imp = {m: re.findall(r"^(?:public )?import ([\w.]+)$", b, re.M) for m, b in src.items()}
    assert imp["Challenge"] == imp["Holsm.Statement"] == ["Mathlib"]
    assert imp["Axioms"] == ["Solution"]
    seen, todo = set(), ["Solution"]
    while todo:
        name = todo.pop()
        if name in seen or name == "Mathlib":
            continue
        assert name == "Solution" or name.startswith("Holsm."), name
        seen.add(name)
        todo.extend(imp[name])
    assert seen == set(src) - {"Challenge", "Axioms"}, set(src) - seen
    print(f"Solution import closure={len(seen)} project modules, independent of Challenge")
    assert cfg["theorem_names"] == TARGETS
    assert cfg == dict(challenge_module="Challenge", solution_module="Solution",
                       theorem_names=TARGETS, permitted_axioms=STANDARD)
    assert json.loads(tree["comparator.json"].read_text()) == cfg
    assert ch.startswith(src["Holsm.Statement"])
    # All the named statement slots have private, exact-type postulates
    # on the problem side only. Each has a separate concrete Solution proof.
    slots = list(re.finditer(r"^private axiom spec_(\w+)([\s\S]*?)\n\n/-- ([^\n]*) -/\n"
                             r"theorem \1\2 :=\n  spec_\1 [^\n]+$", ch, re.M))
    names = [t.split(".")[-1] for t in TARGETS]
    assert len(set(names)) == len(names) and [m[1] for m in slots] == names
    assert re.findall(r"^theorem (\w+)", ch, re.M) == names
    assert len(slots) == ch.count("private axiom ")
    joined = "\n".join(src[m] for m in sorted(seen))
    for m in slots:
        assert joined.count("\ntheorem " + m[1] + m[2] + " :=") == 1, m[1]
        assert ch.count("spec_" + m[1] + " ") == 2
    for name, body in src.items():
        if name == "Challenge":
            body = re.sub(r"^private axiom spec_\w+ ", "", body, flags=re.M)
        bad = re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|unsafe|"
                        r"extern|run_cmd|implemented_by|partial|opaque)\b", body)
        assert not bad, (name, bad[0] if bad else "")
    print(f"matched statement texts={len(slots)} private specification slots={len(slots)}")
    print("proof source declarations with forbidden primitives or extra axioms=0")


def audit_tools(api):
    assert (ROOT / "lean-toolchain").read_text().strip() == TOOLCHAIN
    assert output("lean", "--githash") == LEAN
    assert api.supported_toolchain(TOOLCHAIN) == "v4.36.0"
    assert api.STANDARD_AXIOMS == set(STANDARD)
    print(output("lean", "--version"))
    print(output("lake", "--version"))
    print("Palomar tool fingerprints")
    for name in ("verify_submission", "submission_contract", "source_requirements"):
        print(name, digest(REF / "scripts" / (name + ".py")))
    pinned = json.loads((REF / "checker-revisions.json").read_text())["checkers"][TOOLCHAIN]
    assert pinned["binary_sha256"]["con-ron"] == CON_RON == digest(Path(os.environ["CON_RON"]))
    print(f"con-ron {pinned['release_tag']} sha256={CON_RON}")
    spec = tomllib.loads((ROOT / "lakefile.toml").read_text())
    assert spec["require"] == [{"name": "mathlib", "scope": "leanprover-community", "rev": "v4.36.0"}]
    assert api.repository_license_file(ROOT) == ROOT / "LICENSE"
    assert digest(ROOT / "LICENSE") == LICENSE
    print("Apache-2.0 sha256=" + LICENSE)


def audit_dependencies(api):
    packages = api.manifest_packages(ROOT)
    dirs = {}
    for item in sorted(packages, key=lambda x: x["name"]):
        name = item["name"]
        path = api.package_checkout(ROOT, item, checkout=ROOT)
        assert path == ROOT / ".lake/packages" / name
        assert output("git", "--no-optional-locks", "rev-parse", "HEAD", cwd=path) == item["revision"]
        remote = output("git", "--no-optional-locks", "remote", "get-url", "origin", cwd=path)
        assert remote.removesuffix(".git") == item["url"] == "https://github.com/" + item["repository"]
        assert not output("git", "--no-optional-locks", "status", "--short", cwd=path), name
        dirs[name] = path
        print("dependency", name, item["revision"])
    mathlib = next(p for p in packages if p["name"] == "mathlib")
    assert mathlib["revision"] == MATHLIB and mathlib["repository"] == "leanprover-community/mathlib4"
    roots, aliases = api.allowed_roots()
    root = next(r for r in roots if r["repository"] == mathlib["repository"])
    assert root["trust_level"] == "high" and root["include_pinned_manifest_closure"]
    closure = api.manifest_packages(dirs["mathlib"])
    actual = {p["name"]: p for p in packages}
    assert set(actual) == {"mathlib"} | {p["name"] for p in closure}
    api.trusted_package_url_map(packages, [mathlib, *closure])
    for p in closure:
        have = actual[p["name"]]
        assert have["revision"] == p["revision"]
        assert api.canonical_repository(have["repository"], aliases) == api.canonical_repository(
            p["repository"], aliases)
    assert api.check_mathlib_toolchain(ROOT, packages, checkout=ROOT, project_toolchain=TOOLCHAIN,
                                        project_toolchain_path="lean-toolchain") == [
        {"revision": MATHLIB, "toolchain": TOOLCHAIN}]
    prefix = Path(output("lean", "--print-prefix")).resolve()
    # Check direct imports against the pinned closure with no project build directory on either search path.
    env = os.environ.copy()
    env["LEAN_SRC_PATH"] = os.pathsep.join(map(str, [*dirs.values(), prefix / "src/lean/lake"]))
    env["LEAN_PATH"] = os.pathsep.join(map(str, [prefix / "lib/lean", *(
        path / ".lake/build/lib/lean" for path in dirs.values())]))
    deps = {Path(line).resolve() for line in output(
        prefix / "bin/lean", "-j1", "--src-deps", ROOT / "Challenge.lean", env=env).splitlines()}
    assert dirs["mathlib"] / "Mathlib.lean" in deps
    allow = {name: (root["repository"], root["trust_level"]) for name in dirs}
    report = api.audit_challenge_sources(ROOT, checkout=ROOT, dependency_sources=sorted(deps),
                                         lean_prefix=prefix, allowlist=allow,
                                         writable_directories=[ROOT / ".lake/build"])
    assert not report["untrusted_sources"] and report["trust_level"] == "high"
    print("Challenge source dependencies", len(deps), report)


def audit_axioms(path):
    expected = re.findall(r"^#print axioms (\S+)$", (ROOT / "Axioms.lean").read_text(), re.M)
    assert len(expected) == len(set(expected)) and set(TARGETS) <= set(expected)
    actual = []
    for line in path.read_text().splitlines():
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
        assert m, line
        used = set(m[2].split(", ")) if m[2] else set()
        assert used <= set(STANDARD), line
        actual.append(m[1])
    assert actual == expected
    print(f"#print axioms checked={len(actual)} standard whitelist only, sha256={digest(path)}")


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "fingerprint":
        fingerprint()
    elif mode == "axioms":
        audit_axioms(Path(sys.argv[2]))
    elif mode == "dependencies":
        audit_dependencies(api_module())
    elif mode == "sources":
        a = api_module()
        audit_tools(a)
        config = a.load_comparator_config(ROOT / "comparator.json")
        audit_sources(a, config)
        data = a.submission_contract.load_formalization_metadata(ROOT / "formalization.yaml")
        assert data["version"] == "v0.4" and data["project"]["license"] == "Apache-2.0"
        assert data["alignment"]["targets"] == TARGETS
        assert data["status"]["sorry_count"] == data["status"]["sorry_in_definitions"] == 0
        assert set(data["status"]["axioms"]) == set(STANDARD)
        print("formalization.yaml passes Palomar's mechanical metadata contract")
    else:
        raise SystemExit(f"unknown audit mode {mode}")
