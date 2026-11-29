"""Compile the staged small-prime proofs in the existing HPC Lean workspace."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path, PurePosixPath
import re
from shutil import copy2
import subprocess
import tarfile
import tempfile


SOURCE_URLS = {
    "KummerCriterion-470de714.source.tar.gz":
        "https://codeload.github.com/riccardobrasca/KummerCriterion/tar.gz/470de714f3de5a1ec8c0f6209502c1c5272c2c43",
    "flt-regular-bd81b78b.source.tar.gz":
        "https://codeload.github.com/leanprover-community/flt-regular/tar.gz/bd81b78ba6e9f1c57215ff096e9e8f45d5d4b54b",
}


def check_hash(path, expected):
    if sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError(f"source digest mismatch for {path}")


def stage_dependencies(workspace, manifest):
    records = {item["module"]: item["sha256"] for item in manifest["dependency_order"]}
    sources = workspace / "dependencies"
    for archive_name, digest in manifest["source_archives"].items():
        path = workspace / archive_name
        subprocess.run(["curl", "-fLsS", "--max-time", "60", SOURCE_URLS[archive_name],
                        "-o", str(path)], check=True)
        check_hash(path, digest)
        with tarfile.open(path, "r:gz") as archive:
            for member in archive:
                relative = PurePosixPath(*PurePosixPath(member.name).parts[1:])
                if not member.isfile() or relative.suffix != ".lean":
                    continue
                module = ".".join(relative.with_suffix("").parts)
                if module not in records:
                    continue
                with archive.extractfile(member) as src:
                    data = src.read()
                if sha256(data).hexdigest() != records[module]:
                    raise ValueError(f"unexpected source at {module}")
                dest = sources.joinpath(*module.split(".")).with_suffix(".lean")
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(data)
    for module in records:
        check_hash(sources.joinpath(*module.split(".")).with_suffix(".lean"), records[module])
    return sources


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output_parent", type=Path)
    parser.add_argument("verified_lean_path")
    parser.add_argument("--resume-log", type=Path)
    args = parser.parse_args()
    bundle = Path(__file__).resolve().parent
    local_sources = bundle
    manifest = json.loads((bundle / "regularity-source-closure.json").read_text())
    checks = json.loads((bundle / "small-odd-replay-modules.json").read_text())
    for module, digest in checks["sha256"].items():
        check_hash(local_sources / f"{module}.lean", digest)
    parent = args.output_parent.resolve()
    lean = os.environ.get("K124_LEAN_BIN", "lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    previous = None
    previous_builds = {}
    if args.resume_log:
        prior_log = args.resume_log.read_text()
        result = re.search(r"^RESULT_DIR (.+)$", prior_log, re.MULTILINE)
        if not result or version not in prior_log.splitlines():
            raise ValueError("the previous replay log must identify its result directory and the same Lean version")
        previous = Path(result[1]).resolve()
        if previous.parent != parent or not previous.is_dir():
            raise ValueError("the previous result directory must be inside the replay output parent")
        previous_builds = {
            module: (int(size), digest)
            for module, size, digest in re.findall(
                r"^MODULE_OK ([\w.]+) (\d+) ([a-f0-9]{64})$", prior_log, re.MULTILINE
            )
        }
    workspace = Path(tempfile.mkdtemp(prefix="small-odd-primes-lean.", dir=parent))
    print("RESULT_DIR", workspace, flush=True)
    objects = workspace / "objects"
    objects.mkdir()
    print(version, flush=True)
    env = {**os.environ, "LEAN_PATH": f"{objects}:{args.verified_lean_path}"}

    def build(module, source_root, options=()):
        nonlocal previous
        relative = Path(*module.split("."))
        source = source_root / relative.with_suffix(".lean")
        digest = sha256(source.read_bytes()).hexdigest()
        target = objects / relative.with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        log = workspace / f"{module}.log"
        if previous:
            prior_object = previous / "objects" / relative.with_suffix(".olean")
            prior_log = previous / log.name
            if (prior_object.is_file() and prior_log.is_file()
                    and previous_builds.get(module) == (prior_object.stat().st_size, digest)
                    and not re.search(r"sorryAx|uses 'sorry'|: error", prior_log.read_text(errors="replace"))):
                for artifact in prior_object.parent.glob(f"{prior_object.name}*"):
                    copy2(artifact, target.parent / artifact.name)
                copy2(prior_log, log)
                print("REUSED", module, flush=True)
                print("MODULE_OK", module, target.stat().st_size, digest, flush=True)
                print(log.read_text(), end="", flush=True)
                return
            # Later proofs may import this module. Continue from here with fresh objects.
            previous = None
        print("CHECKING", module, flush=True)
        with log.open("w") as result:
            process = subprocess.run(
                [lean, f"--root={source_root}", "--tstack=400000", *options,
                 "-o", str(target), str(source)],
                env=env, stdout=result, stderr=subprocess.STDOUT, check=False,
            )
        content = log.read_text(errors="replace")
        if (process.returncode or not target.is_file() or target.stat().st_size == 0
                or re.search(r"sorryAx|uses 'sorry'", content)):
            print("\n".join(content.splitlines()[-35:]), flush=True)
            raise SystemExit(f"build failed at {module}")
        print("MODULE_OK", module, target.stat().st_size, digest, flush=True)
        if content:
            print(content, end="", flush=True)

    for module in checks["core"]:
        build(module, local_sources)
    if previous and (previous / "dependencies").is_dir():
        upstream = previous / "dependencies"
        for item in manifest["dependency_order"]:
            relative = Path(*item["module"].split(".")).with_suffix(".lean")
            check_hash(upstream / relative, item["sha256"])
    else:
        upstream = stage_dependencies(workspace, manifest)
    upstream_options = (
        "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3"
    )
    for item in manifest["dependency_order"]:
        build(item["module"], upstream, upstream_options)
    for module in checks["with_regularity"]:
        build(module, local_sources)
    print("SMALL_ODD_PRIME_REPLAY_OK")


if __name__ == "__main__":
    main()
