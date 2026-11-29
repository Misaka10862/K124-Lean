import EisensteinProbe2TypeII
import EisensteinProbe2AdjointPlus
import EisensteinProbe2AdjointMinus
import EisensteinProbe5TypeII
import EisensteinProbe5AdjointPlus
import EisensteinProbe5AdjointMinus
import CertificateData

namespace K124

theorem eisensteinClassicalC2 :
    EisensteinProbe2TypeII.test.det.natAbs = c2 :=
  EisensteinProbe2TypeII.determinantNatAbs

theorem eisensteinClassicalJ2 :
    (EisensteinProbe2AdjointPlus.test.det * EisensteinProbe2AdjointMinus.test.det).natAbs = j2 := by
  rw [Int.natAbs_mul, EisensteinProbe2AdjointPlus.determinantNatAbs, EisensteinProbe2AdjointMinus.determinantNatAbs]
  decide +kernel

#print axioms eisensteinClassicalC2
#print axioms eisensteinClassicalJ2

theorem eisensteinClassicalC5 :
    EisensteinProbe5TypeII.test.det.natAbs = c5 :=
  EisensteinProbe5TypeII.determinantNatAbs

theorem eisensteinClassicalJ5 :
    (EisensteinProbe5AdjointPlus.test.det * EisensteinProbe5AdjointMinus.test.det).natAbs = j5 := by
  rw [Int.natAbs_mul, EisensteinProbe5AdjointPlus.determinantNatAbs, EisensteinProbe5AdjointMinus.determinantNatAbs]
  decide +kernel

#print axioms eisensteinClassicalC5
#print axioms eisensteinClassicalJ5

end K124
