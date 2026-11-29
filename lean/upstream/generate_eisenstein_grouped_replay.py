"""Generate the exact Lean modules for the mixed Eisenstein CRT replay."""

import argparse
from pathlib import Path

from generate_eisenstein_residue_batches import generate, reconstruction_count


BATCH_SIZE = 16
LEGACY_PREFIX = {2: 204, 5: 203}
PILOTS = {2: 300, 5: 400}


def bridge_source(q):
    ns = f"EisensteinUnitaryCRT{q}"
    return f"""import EisensteinUnitaryFastCRT{q}
import GroupedDeterminantFallback

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace K124.{ns}

open private checkedPrimes checkedColumnBound checkedValueBound checkedModulusSize
  checkedExpectedResidues from {ns}

theorem determinantFromPrimeCastResidues
    (h : ∀ r ∈ records, (shifted.map fun z => (z : ZMod r.1)).det = (expected : ZMod r.1)) :
    shifted.det = expected := by
  apply determinantEqOfCheckedPrimeResidues shifted moduli columnBound expected _
    checkedColumnBound checkedValueBound checkedModulusSize _
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact of_decide_eq_true (List.all_eq_true.mp checkedPrimes r hr)
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact h r hr

theorem fastResidueBatchCovers (start count : ℕ)
    (h : (((records.drop start).take count).all verifyFastResidue) = true) :
    ∀ r ∈ (records.drop start).take count,
      (shifted.map fun z => (z : ZMod r.1)).det = (expected : ZMod r.1) := by
  intro r hr
  have hRecord : r ∈ records := List.mem_of_mem_drop (List.mem_of_mem_take hr)
  exact (verifyFastResidueSound r (List.all_eq_true.mp h r hr)).trans
    (of_decide_eq_true (List.all_eq_true.mp checkedExpectedResidues r hRecord))

theorem castResiduesOfTakeDrop (rs : List (ℕ × ℕ)) (k : ℕ)
    (takeOk : ∀ r ∈ rs.take k, (shifted.map fun z => (z : ZMod r.1)).det = (expected : ZMod r.1))
    (dropOk : ∀ r ∈ rs.drop k, (shifted.map fun z => (z : ZMod r.1)).det = (expected : ZMod r.1)) :
    ∀ r ∈ rs, (shifted.map fun z => (z : ZMod r.1)).det = (expected : ZMod r.1) := by
  intro r hr
  rw [← List.take_append_drop k rs, List.mem_append] at hr
  exact hr.elim (takeOk r) (dropOk r)

#print axioms determinantFromPrimeCastResidues

end K124.{ns}
"""


def batch_source(q, i, start):
    return f"""import EisensteinUnitaryCRT{q}
import GroupedDeterminantFallback

namespace K124.EisensteinUnitaryCRT{q}

theorem groupedBatch{i:03} :
    ∀ record ∈ (records.drop {start}).take {BATCH_SIZE},
      (shifted.map fun z => (z : ZMod record.1)).det = (expected : ZMod record.1) :=
  determinantBatchSound shifted expected _ (by native_decide)

end K124.EisensteinUnitaryCRT{q}
"""


def exact_source(q, bridge, batches):
    imports = [bridge] + [batch["module"] for batch in batches]
    ns = f"EisensteinUnitaryCRT{q}"
    end = len(batches) * BATCH_SIZE
    headers = "\n".join(f"import {module}" for module in imports)
    result = [f"""{headers}

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace K124.{ns}

private theorem checkedSuffix{len(batches):03} :
    ∀ record ∈ records.drop {end},
      (shifted.map fun z => (z : ZMod record.1)).det = (expected : ZMod record.1) := by
  have hEmpty : records.drop {end} = [] := by native_decide
  intro record hr
  rw [hEmpty] at hr
  exact (List.not_mem_nil hr).elim
"""]
    for i in reversed(range(len(batches))):
        batch = batches[i]
        start = batch["start"]
        term = batch["term"]
        result.append(f"""private theorem checkedSuffix{i:03} :
    ∀ record ∈ records.drop {start},
      (shifted.map fun z => (z : ZMod record.1)).det = (expected : ZMod record.1) := by
  apply castResiduesOfTakeDrop _ {BATCH_SIZE} {term}
  rw [List.drop_drop]
  exact checkedSuffix{i+1:03}
""")
    result.append(f"""theorem exactUnitaryDeterminantGrouped : shifted.det = expected :=
  determinantFromPrimeCastResidues (by simpa only [List.drop_zero] using checkedSuffix000)

#print axioms exactUnitaryDeterminantGrouped

end K124.{ns}
""")
    return "\n".join(result)


def generate_grouped_replay(source, output, q):
    output.mkdir(parents=True, exist_ok=True)
    old_modules = generate(source, output, q, BATCH_SIZE, True)
    count = reconstruction_count(source, q)
    bridge = f"EisensteinUnitaryGroupedCRT{q}"
    (output / f"{bridge}.lean").write_text(bridge_source(q))
    batches = []
    for i, start in enumerate(range(0, count, BATCH_SIZE)):
        if i < LEGACY_PREFIX[q]:
            module = old_modules[i]
            term = f"(fastResidueBatchCovers _ _ verifiedBatch{i:03})"
        elif i == PILOTS[q]:
            module = f"EisensteinGroupedPilot{q}"
            term = f"groupedPilot{i:03}"
        else:
            module = f"EisensteinGroupedCRT{q}Batch{i:03}"
            term = f"groupedBatch{i:03}"
            (output / f"{module}.lean").write_text(batch_source(q, i, start))
        batches.append(dict(module=module, term=term, start=start))
    exact = f"{bridge}Exact"
    (output / f"{exact}.lean").write_text(exact_source(q, bridge, batches))
    names = [batch["module"] for batch in batches]
    (output / f"{bridge}Batches.txt").write_text("\n".join(names) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--prime", type=int, choices=(2, 5), required=True)
    args = parser.parse_args()
    generate_grouped_replay(args.source, args.output, args.prime)


if __name__ == "__main__":
    main()
