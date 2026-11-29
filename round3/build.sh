#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
PYTHON=${PYTHON:-python3}
CXX=${CXX:-g++}
flags=(-O3 -std=c++17 -fopenmp)
"$CXX" -O3 -std=c++17 -shared -fPIC modular.cpp -o modular.so
for prog in exact_evaluate gaussian_evaluate recover_operator composite_det; do
  "$CXX" "${flags[@]}" "$prog.cpp" -lgmpxx -lgmp -o "$prog"
done
# Tested against SciPy's bundled, symbol-prefixed OpenBLAS on Linux.
BLAS_LIB=${BLAS_LIB:-$("$PYTHON" - <<'PY'
from pathlib import Path
import scipy
files=list((Path(scipy.__file__).resolve().parent.parent/'scipy.libs').glob('*openblas*.so'))
if len(files)!=1:
    raise SystemExit('Set BLAS_LIB to a SciPy OpenBLAS library exporting scipy_cblas_dgemm and scipy_openblas_set_num_threads.')
print(files[0])
PY
)}
"$CXX" "${flags[@]}" determinant_crt.cpp -lgmpxx -lgmp "$BLAS_LIB" -Wl,-rpath,"$(dirname "$BLAS_LIB")" -o determinant_crt
printf 'Build complete. Lean is not used.\n'
