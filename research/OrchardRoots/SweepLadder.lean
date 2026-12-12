import SweepTogether

/-!
# Arbitrarily many pairwise disjoint dense families attached to the same line
-/

namespace OrchardRoots.Sweep
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry

variable {S B D : Finset ℝ²} {T U : Finset Line} {C m R h : ℕ} {M : Finset ℕ} {L : Line}

def scale (R d j : ℕ) := d*(338*R+1)^j

lemma growing {d : ℕ} (rp : 0 < R) (dp : 0 < d) : StrictMono (scale R d) := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold scale
  apply (Nat.mul_lt_mul_left dp).mpr
  rw [pow_succ]
  exact lt_mul_of_one_lt_right (by positivity) (by omega)

lemma geometric {d : ℕ} (rp : 0 < R) (dp : 0 < d) (j : ℕ) :
    Separated ((range j).image (scale R d)) R := by
  intro m hm
  obtain ⟨i,_,rfl⟩ := mem_image.mp hm
  have s := growing rp dp
  have sub : (((range j).image (scale R d)).filter (· < scale R d i)) ⊆
      (range i).image (scale R d) := by
    intro w hw
    obtain ⟨a,l⟩ := mem_filter.mp hw
    obtain ⟨u,_,rfl⟩ := mem_image.mp a
    exact mem_image.mpr ⟨u,mem_range.mpr (s.lt_iff_lt.mp l),rfl⟩
  refine (Nat.mul_le_mul_left _ (sum_le_sum_of_subset sub)).trans ?_
  rw [sum_image s.injective.injOn]
  unfold scale
  rw [←mul_sum]
  have e := geom_sum_mul_add (338*R) i
  calc
    _ = d*((∑ t ∈ range i, (338*R+1)^t)*(338*R)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- Set the starting scale and number of sizes independently of the input size.
For at least half of the original family, there are at least j simultaneous
dense configurations. For each such root their points coincide only on that line. -/
theorem attached (cap : NonCollinearFor 5 (S : Set ℝ²)) (sub : ∀ l ∈ T, l ∈ four S)
    (cp : 0 < C) (mass : S.card^2 ≤ C*T.card) (d j : ℕ) (dp : 0 < d) (jp : 0 < j)
    (big : scale (280*C) d (2*j) ≤ S.card) :
    ∃ V ⊆ T, T.card ≤ 2*V.card ∧ ∀ l ∈ V, ∃ G : Finset ℕ, j ≤ G.card ∧
      (∀ m ∈ G, d ≤ m ∧ m ≤ scale (280*C) d (2*j)) ∧
      Together S T (560*C) l G := by
  let M := (range (2*j)).image (scale (280*C) d)
  have rp : 0 < 280*C := by positivity
  have s := growing rp dp
  have sz : M.card = 2*j := (card_image_of_injective _ s.injective).trans (card_range _)
  have ne : M.Nonempty := card_pos.mp (by omega)
  have ok (m : ℕ) (a : m ∈ M) : d ≤ m ∧ m ≤ scale (280*C) d (2*j) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp a
    exact ⟨(by simpa [scale] using s.monotone (Nat.zero_le i)),s.monotone (mem_range.mp hi).le⟩
  have sep : Separated M (70 * C * 2^2) := by
    rw [show 70*C*2^2 = 280*C by ring]
    exact geometric rp dp _
  obtain ⟨V,v,h,c⟩ := shared_root cap sub cp mass 2 ne
    (fun m hm => ⟨dp.trans_le (ok _ hm).1,(ok _ hm).2.trans big⟩) sep
  refine ⟨V,v,by omega,?_⟩
  intro l hl
  obtain ⟨G,gm,a,w⟩ := c l hl
  rw [show 2*(70*C*2^2) = 560*C by ring] at w
  exact ⟨G,by omega,fun m hm => ok _ (gm hm),w⟩

end
end OrchardRoots.Sweep

#print axioms OrchardRoots.Sweep.geometric
#print axioms OrchardRoots.Sweep.attached
