import ZoneWires

/-!
# Affine functions and interpolation on intervals
-/

namespace OrchardRoots.Roof
open Finset
open scoped Classical
noncomputable section


variable {α β : Type} {A B : Finset α} {T U V : Finset β}
  {p q z : α} {i j : β} {k m n d b D M J K : ℕ} {s t u v w h : ℝ}


abbrev Ray := ℝ × ℝ

def read (a : Ray) (t : ℝ) := a.2 + t*a.1

def through (s w t h : ℝ) : Ray :=
  ((h-w)/(t-s),w-s*((h-w)/(t-s)))

variable {a c : Ray}

lemma at_left (s w t h : ℝ) : read (through s w t h) s = w := by
  simp only [read,through]
  ring

lemma at_right (l : s < t) (w h : ℝ) : read (through s w t h) t = h := by
  simp only [read,through]
  have e := div_mul_cancel₀ (h-w) (sub_ne_zero.mpr l.ne')
  linear_combination e

lemma interpolate (l : s ≤ u) (r : u ≤ t)
    (a₁ : read a s ≤ read c s) (a₂ : read a t ≤ read c t) : read a u ≤ read c u := by
  unfold read at *
  rcases le_total a.1 c.1 with e|e
  · nlinarith only [a₁,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr e)]
  nlinarith only [a₂,mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr e)]

lemma outside (l : s < t) (a₁ : read a s = read c s)
    (a₂ : read a t ≤ read c t) (left : u ≤ s) : read c u ≤ read a u := by
  unfold read at *
  have o : a.1 ≤ c.1 := by
    by_contra! h
    nlinarith only [a₁,a₂,mul_pos (sub_pos.mpr l) (sub_pos.mpr h)]
  nlinarith only [a₁,mul_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr o)]

lemma beyond (l : s < t) (a₁ : read a s ≤ read c s) (a₂ : read a t = read c t)
    (right : t ≤ u) : read c u ≤ read a u := by
  unfold read at *
  have o : c.1 ≤ a.1 := by
    by_contra! h
    nlinarith only [a₁,a₂,mul_pos (sub_pos.mpr l) (sub_pos.mpr h)]
  nlinarith only [a₂,mul_nonneg (sub_nonneg.mpr right) (sub_nonneg.mpr o)]

lemma cross_between (l : s < t) (as' : read c s < read a s) (at' : read a t < read c t) :
    ∃ u, s < u ∧ u < t ∧ read a u = read c u := by
  let f := fun r => read a r - read c r
  have co : Continuous f := by unfold f read;fun_prop
  have e : (0:ℝ) ∈ Set.Icc (f t) (f s) :=
    ⟨sub_nonpos.mpr at'.le,sub_nonneg.mpr as'.le⟩
  obtain ⟨u,⟨b,h⟩,z⟩ := intermediate_value_Icc' l.le co.continuousOn e
  have eq := sub_eq_zero.mp z
  refine ⟨u,b.lt_of_ne ?_,h.lt_of_ne ?_,eq⟩
  · exact fun g => as'.ne' (g.symm ▸ eq)
  exact fun g => at'.ne (g ▸ eq)

end
end OrchardRoots.Roof

#print axioms OrchardRoots.Roof.interpolate
#print axioms OrchardRoots.Roof.cross_between
