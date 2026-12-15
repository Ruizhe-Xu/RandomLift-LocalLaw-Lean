#!/usr/bin/env python3
"""Build RandomLift and audit its compiled declarations with Lean 4.

--prepare       check source layout and write the input inventory without Lean
--incremental   explicitly request the default dependency-aware Lake build
--audit-only    require Lake to find all targets already up to date

Lake reuses its build cache. Every audit is rerun in all build modes.
Explicit mathematical hypotheses are described in EXTERNAL_ARGUMENTS.md.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "validation"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
WARNING = "Axiom checks do not discharge explicit mathematical hypotheses. See EXTERNAL_ARGUMENTS.md."


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def save(name, obj):
    (OUT / name).write_text(json.dumps(obj, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_sources(report):
    files = [Path("RandomLift.lean"), *sorted(Path("RandomLift").rglob("*.lean"))]
    modules = {".".join(p.with_suffix("").parts): p for p in files}
    graph = {}
    for name, path in modules.items():
        text = path.read_text(encoding="utf-8")
        # A conservative token check, in addition to Lean's axiom traversal.
        forbidden = re.search(r"\b(sorry|sorryAx|admit|native_decide|axiom|unsafe|implemented_by)\b", text)
        if forbidden:
            raise ValueError(f"{path} contains a restricted token: {forbidden.group()}")
        imports = set(re.findall(r"^import\s+(RandomLift(?:\.\w+)*)\b", text, re.M))
        require(imports <= modules.keys(), f"Missing imports in {path}: {imports - modules.keys()}")
        graph[name] = imports
    seen, pending = set(), ["RandomLift"]
    while pending:
        key = pending.pop()
        if key not in seen:
            seen.add(key)
            pending.extend(graph[key])
    require(seen == modules.keys(), f"Unimported modules: {modules.keys() - seen}")
    require({"RandomLift.Full", "RandomLift.Paper", "RandomLift.Paper.Main"} <= seen,
            "Missing a project entry point")

    index = json.loads(Path("source/blueprint.json").read_text(encoding="utf-8"))
    blueprint = Path("source/main.formalized.tex")
    require(digest(blueprint) == index["blueprint_sha256"], "The blueprint hash has changed")
    labels = re.findall(r"^\\nodeid\{([^}]+)\}", blueprint.read_text(encoding="utf-8"), re.M)
    require(labels == [row["id"] for row in index["nodes"]] and len(set(labels)) == len(labels),
            "The blueprint and its index have different labels or label order")
    links = Path("CORRESPONDENCE.md").read_text(encoding="utf-8")
    for row in index["nodes"]:
        tag = row["id"]
        require(row["modules"] and set(row["modules"]) <= seen, f"Unknown module at {tag}")
        require(set(row["uses"]) <= set(labels), f"Unknown prerequisite at {tag}")
        require(f"| `{tag}` |" in links, f"Missing correspondence row for {tag}")
    article = Path("source/main.tex").read_text(encoding="utf-8")
    blocks = re.findall(r"\\begin\{(theorem|lemma|proposition|definition|corollary)\}"
                        r"(.*?)\\end\{\1\}", article, re.S)
    article_labels = [m[1] for _, body in blocks if (m := re.search(r"\\label\{([^}]+)\}", body))]
    require(article_labels and all(f"| `{tag}` |" in links for tag in article_labels),
            "The correspondence table is missing a manuscript label")
    report["manuscript_labels"] = len(article_labels)
    for doc in [*Path(".").glob("*.md"), Path("source/README.md")]:
        for target in re.findall(r"\]\(([^)]+)\)", doc.read_text(encoding="utf-8")):
            if not target.startswith(("https://", "http://", "#")):
                require((doc.parent / target.split("#")[0]).exists(), f"Broken link in {doc}: {target}")

    inputs = files + [Path("ProofRouteAudit.lean"), *sorted(Path("scripts").glob("*.lean")),
                      Path("scripts/verify.py"), Path("lakefile.toml"), Path("lean-toolchain"),
                      Path("lake-manifest.json"), *sorted(Path("source").glob("*.*"))]
    hashes = {p.as_posix(): digest(p) for p in inputs if p.is_file() and
              (p.parent != Path("source") or p.suffix in {".tex", ".bib", ".json", ".png"})}
    save("inputs.json", hashes)
    report.update(module_count=len(files), blueprint_labels=len(labels),
                  input_manifest_sha256=digest(OUT / "inputs.json"))
    print(f"Checked {len(files)} modules, {len(article_labels)} article labels and "
          f"{len(labels)} blueprint labels.", flush=True)
    return hashes


def run(log, *args):
    cmd = ["lake", *args]
    print(" ".join(cmd), flush=True)
    path = OUT / (log + ".log")
    with path.open("wb") as stream:
        result = subprocess.run(cmd, stdout=stream, stderr=subprocess.STDOUT)
    text = path.read_text(encoding="utf-8", errors="replace")
    if result.returncode:
        print(text[-4000:], file=sys.stderr)
        raise ValueError(f"{log} failed with exit code {result.returncode}. See {path}")
    return text


def match(pattern, text, log):
    result = re.search(pattern, text, re.M)
    require(result, f"Expected summary missing in {log}.log")
    return result.groups()


def audit(report, args):
    opts = ["--no-build"] if args.audit_only else []
    run("build", *opts, "build")
    report["lean_version"] = run("lean_version", "env", "lean", "--version").strip()
    run("statements", "env", "lean", "scripts/Statements.lean")
    axioms = run("axiom_audit", "env", "lean", "scripts/AxiomAudit.lean")
    mods, entries, names = match(r"^Checked (\d+) modules, (\d+) theorem declarations\. Axioms: \[(.*?)\]",
                                 axioms, "axiom_audit")
    used = {n.strip() for n in names.split(",") if n.strip()}
    require(int(mods) == report["module_count"], "Module count differs from the compiled audit")
    require(used <= STANDARD, f"Extra axioms: {used - STANDARD}")
    report.update(axioms_used=sorted(used), theorem_entries=int(entries))

    signatures = run("theorem_signatures", "env", "lean", "scripts/SignatureAudit.lean")
    count = int(match(r"^THEOREM_COUNT (\d+)$", signatures, "theorem_signatures")[0])
    inventory = re.findall(r"^THEOREM (\S+) (.+?) : ", signatures, re.M)
    require(0 < count == len(inventory) == len({n for _, n in inventory}) <= int(entries),
            "The signature inventory is incomplete or has duplicate names")
    report.update(theorem_count=count)
    save("theorem_inventory.json", [dict(module=m, name=n) for m, n in inventory])

    routes = run("proof_routes", "env", "lean", "ProofRouteAudit.lean")
    route_count = int(match(r"^PROOF_ROUTE_COUNT (\d+)$", routes, "proof_routes")[0])
    require(route_count == len(re.findall(r"^ROUTE_PASS ", routes, re.M)) >= 18,
            "Incomplete proof route audit")
    report.update(checked_proof_routes=route_count)
    replay = run("kernel_replay", "env", "lean", "--run", "scripts/Replay.lean")
    decls, thms, nmods = match(r"^Lean kernel replay passed for (\d+) declarations "
                               r"\((\d+) theorems\) in (\d+) project modules\.", replay, "kernel_replay")
    require(int(nmods) == int(mods) and int(thms) == count, "Kernel replay count mismatch")
    report.update(replayed_declarations=int(decls), replayed_theorems=int(thms))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group()
    for opt in ["--prepare", "--incremental", "--audit-only"]:
        mode.add_argument(opt, action="store_true")
    args = parser.parse_args()
    os.chdir(ROOT)
    OUT.mkdir(exist_ok=True)
    # Discard only files written by this script. Never reuse a previous pass.
    for f in ["verification.json", "inputs.json", "theorem_inventory.json", "build.log",
              "lean_version.log", "statements.log", "axiom_audit.log", "theorem_signatures.log",
              "proof_routes.log", "kernel_replay.log"]:
        (OUT / f).unlink(missing_ok=True)
    report = {"passed": False, "assumption_warning": WARNING}
    try:
        hashes = check_sources(report)
        if args.prepare:
            print("Source checks complete. Run the full command to verify the proofs.")
            return 0
        audit(report, args)
        for name, value in hashes.items():
            require(digest(Path(name)) == value, f"Input changed during verification: {name}")
        report["passed"] = True
    except (OSError, ValueError, KeyError) as exc:
        report["error"] = str(exc)
        print(exc, file=sys.stderr)
    save("verification.json", report)
    if report["passed"]:
        print(f"PASS: {report['theorem_count']} theorem names, {report['checked_proof_routes']} proof routes.")
        print(WARNING)
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
