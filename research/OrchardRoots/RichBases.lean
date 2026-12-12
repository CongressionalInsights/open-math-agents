import AnchorTable

/-!
# All choices come from the specified subset of cubes
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section

open Energy (Planar Key Aligned choices lineOf)
open LatinTable

def fiberAt (S : Finset Diagram) (t : Triple) := S.filter fun a => a.base = t
def anchorAt (S : Finset Diagram) (t : Triple) := (fiberAt S t).image Diagram.anchor

variable {A : Finset P} {k C : ℕ} {L : Latin} {S : Finset Diagram}

lemma anchored (g : ∀ a ∈ S, Fits L a) (t : Triple) : anchorAt S t ⊆ choices L t := by
  intro u hu
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨hs,rfl⟩ := mem_filter.mp ha
  have h := g _ hs
  have m {x y z : P} (e : (x,y,z) ∈ L.T) : x ∈ L.A ∧ y ∈ L.B ∧ z ∈ L.C := by
    simpa only [mem_product] using L.sub e
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(m h.near₂).1,mem_product.mpr
    ⟨(m h.far₂).1,(m h.near₃).2.1⟩⟩,a.hit,h.move⟩

lemma anchor_size (g : ∀ a ∈ S, Fits L a) (t : Triple) :
    (anchorAt S t).card = (fiberAt S t).card := by
  apply card_image_of_injOn
  intro a ha b hb e
  obtain ⟨sa,ea⟩ := mem_filter.mp ha
  obtain ⟨sb,eb⟩ := mem_filter.mp hb
  exact (g a sa).reconstruct (g b sb) (ea.trans eb.symm) e

lemma sums_to (g : ∀ a ∈ S, Fits L a) :
    ∑ t ∈ L.T, (anchorAt S t).card = S.card := by
  simp only [anchor_size g,fiberAt]
  exact (card_eq_sum_card_fiberwise (f := Diagram.base) (fun _ h => (g _ h).near₀)).symm

lemma lift_bases {U : Finset Triple} {B : ℕ} (heavy : ∀ t ∈ U, A.card^3 ≤ 2*C*(fiberAt S t).card)
    (mass : A.card^2 ≤ B*U.card) :
    A.card^5 ≤ B*(2*C)*(S.filter fun a => a.base ∈ U).card := by
  have h : U.card*A.card^3 ≤ 2*C*(S.filter fun a => a.base ∈ U).card := by
    rw [← sum_card_fiberwise_eq_card_filter,mul_sum]
    simpa only [sum_const,smul_eq_mul,fiberAt] using sum_le_sum heavy
  calc
    _ = A.card^2 * A.card^3 := by ring
    _ ≤ B*U.card*A.card^3 := Nat.mul_le_mul_right _ mass
    _ = B*(U.card*A.card^3) := mul_assoc ..
    _ ≤ _ := (Nat.mul_le_mul_left _ h).trans_eq (mul_assoc ..).symm

theorem rich_bases (k m C : ℕ) (cp : 0 < C) :
    ∃ E N : ℕ, 0 < E ∧ ∀ {A : Finset P} {L : Latin} {S : Finset Diagram},
      N ≤ A.card → Planar A k L → (∀ a ∈ S, Fits L a) → A.card^5 ≤ C*S.card →
      ∃ (R : Finset Triple) (F : Finset Key), F.card = m ∧ A.card^2 ≤ E*R.card ∧
        Aligned L R F ∧ ∀ t ∈ R, A.card^3 ≤ 2*C*(fiberAt S t).card := by
  let δ := (C:ℝ)⁻¹
  have cp' : 0 < (C:ℝ) := by exact_mod_cast cp
  have dp : 0 < δ := inv_pos.mpr cp'
  obtain ⟨E,ep,lower⟩ := reciprocal_budget (δ/2*(δ/4)^m) (by positivity)
  obtain ⟨N,hn⟩ := exists_nat_ge ((m:ℝ)*k/(δ/4))
  refine ⟨E,N+1,ep,?_⟩
  intro A L S sz h g mass
  have size : (m:ℝ)*k ≤ δ/4*A.card := by
    rw [mul_comm (δ/4)]
    exact (div_le_iff₀ (by positivity)).mp (hn.trans (Nat.cast_le.mpr (by omega)))
  have ht : L.T.card ≤ A.card^2 := by
    rw [sq]
    exact L.size.trans (Nat.mul_le_mul (card_le_card h.rows) (card_le_card h.cols))
  have ha : L.anchors.card ≤ A.card^3 := by
    rw [anchors,card_product,card_product,show A.card^3 = A.card * (A.card * A.card) by ring]
    exact Nat.mul_le_mul (card_le_card h.rows)
      (Nat.mul_le_mul (card_le_card h.rows) (card_le_card h.cols))
  have many : δ * (A.card : ℝ)^5 ≤ ↑(∑ t ∈ L.T, (anchorAt S t).card) := by
    rw [sums_to g]
    exact (inv_mul_le_iff₀ cp').mpr (by exact_mod_cast mass)
  obtain ⟨R,rt,hr,F,hF,good⟩ := Transfer.choose_many L.T L.anchors (anchorAt S)
    lineOf (fun u t => lineOf (L.dest u t)) m A.card k (by omega) dp ht ha
    (fun t _ => (anchored g t).trans (filter_subset ..)) many
    (fun t _ q => (card_le_card (filter_subset_filter _ (anchored g t))).trans (h.collision t q)) size
  refine ⟨R,F,hF,lower _ _ hr,⟨rt,
    fun t ht u hu => (mem_filter.mp (anchored g t ((good t ht).2.1 u hu).1)).2,
    fun t ht u hu => ((good t ht).2.1 u hu).2,fun t ht => (good t ht).2.2⟩,?_⟩
  intro t ht
  have a := (good t ht).1
  rw [anchor_size g,div_mul_eq_mul_div,div_le_iff₀ (by positivity),inv_mul_le_iff₀ cp'] at a
  have e : (A.card : ℝ)^3 ≤ 2*C*(fiberAt S t).card := a.trans_eq (by ring)
  exact_mod_cast e

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.rich_bases
