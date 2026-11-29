#!/usr/bin/env bash
# Reconstruct the matrices and exact arithmetic from the supplied compact data.
# Run in a copy of this directory: results/logs are regenerated in place.
set -euo pipefail
cd "$(dirname "$0")"
PYTHON=${PYTHON:-python3}
THREADS=${THREADS:-4}
./build.sh
mkdir -p e62 gaussian62 gaussian_classical62
"$PYTHON" -u classical_checks.py --e 62 --probes 2 5 --independent --output classical_e3_recomputed.json > classical_e3_recomputed.log 2>&1
"$PYTHON" -u unitary_setup.py --e 62 --out e62 > setup62.log 2>&1
for q in 0 2 5; do
  name="B$q"; [[ "$q" == 0 ]] && name=E
  ./exact_evaluate e62/setup.txt "$q" "e62/$name.txt" "$THREADS" > "e62/$name.log" 2>&1
done
./recover_operator e62/E.txt e62/B2.txt e62/B5.txt primes20000.txt e62/operator "$THREADS" > e62/recover.log 2>&1
./determinant_crt e62/operator_C2.txt e62/operator_C5.txt primes20000.txt 62 e62/det "$THREADS" > e62/determinants.log 2>&1
"$PYTHON" derive_first_field.py
"$PYTHON" -u gaussian_setup.py --e 62 --out gaussian62 > gaussian_setup62.log 2>&1
for q in 0 3; do
  name="B$q"; [[ "$q" == 0 ]] && name=E
  ./gaussian_evaluate gaussian62/setup.txt "$q" "gaussian62/$name.txt" "$THREADS" > "gaussian62/$name.log" 2>&1
done
"$PYTHON" -u gaussian_classical.py --e 62 --out gaussian_classical62 > gaussian_classical62.log 2>&1
for name in C4 C8 Jplus Jminus; do
  ./composite_det "gaussian_classical62/$name.txt" e62/reduced_candidate.txt "gaussian_classical62/${name}_residue.txt" "$THREADS" > "gaussian_classical62/${name}_residue.log" 2>&1
done
./composite_det gaussian62/E.txt e62/reduced_candidate.txt gaussian62/E_residue.txt "$THREADS" > gaussian62/E_residue.log 2>&1
./composite_det gaussian62/E.txt e62/reduced_candidate.txt gaussian62/A3_residue.txt "$THREADS" gaussian62/B3.txt 3 62 > gaussian62/A3_residue.log 2>&1
"$PYTHON" -u extra_audit.py > extra_audit.log 2>&1
"$PYTHON" -u gaussian_classical_audit.py > gaussian_classical_audit.log 2>&1
"$PYTHON" -u verify_certificate.py | tee verify_certificate.log
printf '\nAll finite computations passed. External theoretical inputs and Lean are NOT checked by this script.\n'
