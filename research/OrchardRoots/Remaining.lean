import HighCubic
import Both

/-!
# The remaining hypothesis in the fifth reduction
-/

namespace OrchardRoots

open OMA.R_Green69_green_69_R5

theorem green_iff_low : (type_of% @Green69.green_69) ↔ H4 :=
  ⟨low_of_green,fun h => exact_split.mpr ⟨Web.r5_high,h⟩⟩

theorem low_iff_both : H4 ↔
    (type_of% @Green69.green_69) ∧ (type_of% @Erdos101.erdos_101) :=
  joint Web.r5_high

end OrchardRoots

#print axioms OrchardRoots.green_iff_low
#print axioms OrchardRoots.low_iff_both
