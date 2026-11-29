# Reproducing v0.1.0

All commands use the repository root unless a command changes directories. Use Bash, Git, and Python 3.11 or later for the lightweight checks. The original C++/Python replay used x86-64 Linux and Python 3.13.5.

## 1. Verify and unpack the inputs

Download the source and matrix archives and their checksum file from the [v0.1.0 release](https://github.com/Misaka10862/K124-Lean/releases/tag/v0.1.0). Run this in the download directory:

~~~sh
sha256sum -c k124-v0.1.0-SHA256SUMS.txt
tar -xzf k124-v0.1.0-source.tar.gz
tar -xzf k124-v0.1.0-evaluation-matrices.tar.gz -C K124-Lean-0.1.0
cd K124-Lean-0.1.0
sha256sum -c evidence/evaluation-matrices.sha256
~~~

On macOS use `shasum -a 256 -c` in place of `sha256sum -c`. A checkout of the `v0.1.0` tag also provides the source tree. Extract the matrix asset into the checkout to add the five large files under `round3/`. The two recovered Eisenstein operators, Gaussian classical Hecke matrices, setup data, and smaller certificates are in the source tree.

## 2. Run the lightweight checks

Install [Elan](https://github.com/leanprover/elan) or place a Lean **4.33.1** binary on the PATH. The standalone check uses Lean's standard library and `-DwarningAsError=true`.

~~~sh
(cd lean && bash verify.sh)
~~~

The script builds three files and prints axiom reports for the key declarations. An explicit binary can be selected with `LEAN_BIN`. See [the fresh release run](evidence/lean-v0.1.0.log) and [the earlier Linux run](evidence/lean-package.log).

Check the saved integer certificates in a writable copy. This reruns CRT reconstruction, the radical cover, modular unit tests and the Bézout identity from stored integers.

~~~sh
replay_dir=$(mktemp -d)
cp -R round3 "$replay_dir/"
(cd "$replay_dir/round3" && python3 verify_certificate.py)
~~~

The verifier consumes the archived determinant residues. Step 3 recomputes them from the matrix entries. The [release log](evidence/arithmetic-v0.1.0.log) and [original replay log](evidence/recompute-v2.log) record the two scopes.

Additional compact checks use the supplied Python scripts.

~~~sh
python3 evidence/verify_gaussian_modular_groups.py \
  round3/gaussian_classical62/classical_meta.json "$replay_dir/gaussian-modular-groups.json"
cmp evidence/gaussian-modular-groups.json "$replay_dir/gaussian-modular-groups.json"
python3 evidence/verify_unitary_neighbors.py round3 | diff - evidence/unitary-neighbor-labels.json
# Install SymPy 1.14.0 in the Python environment for this check.
python3 evidence/verify_small_odd_primes.py lean/CertificateData.lean | diff - evidence/small-odd-prime-split.json
~~~

The [matrix replay log](evidence/evaluation-matrices-v0.1.0.log) records the release-side regeneration and checksum match. The Gaussian Fourier replay regenerates the five Lean tables and independently checks the three Gaussian Fourier and Hecke coefficient tables.

~~~sh
fourier_dir=$(mktemp -d)
python3 lean/upstream/generate_fourier_certificates.py --round3 round3 --output "$fourier_dir"
python3 evidence/verify_gaussian_fourier.py round3/gaussian_classical62 "$fourier_dir" "$fourier_dir/check.json"
cmp evidence/gaussian-fourier-check.json "$fourier_dir/check.json"
~~~

## 3. Independently recompute the finite arithmetic

Use Linux, GNU C++ with C++17 and OpenMP, GMP development headers, and a Python 3.13 environment with the pinned packages. For example, on Debian/Ubuntu the build dependencies are `g++` and `libgmp-dev`. The bundled SciPy OpenBLAS shared library must expose `scipy_cblas_dgemm` and `scipy_openblas_set_num_threads`. If automatic detection fails, set `BLAS_LIB` to the compatible installed shared library.

~~~sh
python3.13 -m venv "$replay_dir/venv"
"$replay_dir/venv/bin/python" -m pip install -r round3/requirements.txt
(cd "$replay_dir/round3" && PYTHON="$replay_dir/venv/bin/python" THREADS=4 bash run_all.sh)
~~~

The script rewrites derived files and logs in the replay copy. It rebuilds the evaluation/action matrices, recovers both Eisenstein operators, recomputes the exact determinants and Gaussian residues, and runs the closing verifier. Compare the outputs with the [archived replay fingerprints](evidence/replay-comparison.json). The code below checks every recorded output hash.

~~~sh
python3 - "$replay_dir/round3" <<'PY'
from hashlib import file_digest
from pathlib import Path
import json
import sys

replay = Path(sys.argv[1])
records = json.loads(Path("evidence/replay-comparison.json").read_text())["file_hash_checks"]
for name, record in records.items():
    with (replay / name).open("rb") as data:
        digest = file_digest(data, "sha256").hexdigest()
    if digest != record["sha256"]:
        raise SystemExit(f"SHA-256 mismatch: {name}")
print(f"Verified {len(records)} archived replay hashes")
PY
~~~

## 4. Replay the extended Lean development

The extended checks need precompiled upstream modules and generated certificate modules. The [module-by-module guide](lean/upstream/README.md) gives the generators, compilation order and dependency notes for the main chains. The [proof status](docs/FORMALIZATION.md) describes the resulting statements.

1. Use a scratch checkout of the [Alpöge–Claude mirror at `7cbf7a0c`](https://github.com/CocoSgt/riemann-hypothesis-lean/tree/7cbf7a0c32fca1badf05931879a37c3f8a2b03b4). The mirror pins Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The [Mathlib-only Lake configuration](lean/dependencies/) records the same dependency closure for Mathlib-only work.
2. Fetch the [Gaussian patch at `fabdbee9`](https://gitlab.com/HermannWeyl2026/pointwise-hecke-certificates/-/raw/fabdbee9a6126411f35de7d9e881c38579be3c40/evidence/k108-k120/weaken_selmer.patch). Its SHA-256 is `eecf7a3b8a230c75f125496aecff4c2a37c1beac2bf928f4a1287f1ca1dda8cc`. Apply with `git apply /path/to/weaken_selmer.patch` from the upstream checkout root before building the relevant dependencies. See the [third-party notice](THIRD_PARTY_NOTICES.md).
3. In the upstream checkout, fetch the Mathlib cache with `lake exe cache get`. Build the imported upstream modules with `lake build +Fully.Qualified.Module`, or use a compatible compiled workspace from exactly the pinned sources and patch. Obtain the upstream search path with `lake env printenv LEAN_PATH` there. The upstream `LenEqZeroIff` source also needs a local unqualified object as described in the module guide.
4. Build the standalone arithmetic, then use the detailed guide with the patched upstream search path. Generated certificate modules are reproduced from the shipped matrices and their arithmetic witnesses. The Gaussian unitary checker uses `round3/` with the matrix archive extracted as its replay root. The small-prime checker fetches KummerCriterion and flt-regular at the revisions in [its source-closure manifest](lean/upstream/regularity-source-closure.json).

The full extended run involves large batches and much greater CPU, memory, and storage usage than steps 1–2. The [evidence directory](evidence/) preserves historical verification output, source hashes where available, and axiom reports. Publication reruns are recorded separately. Private machine paths in older logs were shortened to source filenames. Per-run source hash lists describe the source snapshots used for those runs, so a historical hash can refer to an earlier version or to a generated module.
