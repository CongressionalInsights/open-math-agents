import Mathlib

/-! Mixed-color counting with affine and ideal pencil centers.
A graph is represented by its slope and intercept. The finite list of candidate
centers may depend on the first target but must work for the original indices. -/
namespace MixedPencils
open Finset
open scoped Classical

abbrev Point := ℝ × ℝ
abbrev Center := Point ⊕ ℝ

def onGraph (f p : Point) : Prop := p.2 = f.1 * p.1 + f.2

def through : Center → Point → Prop
  | .inl z, f => onGraph f z
  | .inr m, f => f.1 = m

private noncomputable def join (p q : Point) : Point :=
  let m := (q.2-p.2)/(q.1-p.1)
  (m, p.2-m*p.1)

private theorem join_eq (p q f : Point) (ne : p ≠ q) (hp : onGraph f p)
    (hq : onGraph f q) : join p q = f := by
  dsimp [onGraph] at hp hq
  have dx : q.1 ≠ p.1 := by
    intro he
    exact ne (Prod.ext he.symm (by rw [hp,hq,he]))
  have m : (q.2-p.2)/(q.1-p.1) = f.1 := by
    apply (div_eq_iff (sub_ne_zero.mpr dx)).2
    rw [hq,hp]; ring
  exact Prod.ext m (by dsimp [join]; rw [m,hp]; ring)

private noncomputable def pencilLine : Center → Point → Point
  | .inl z, a => join z a
  | .inr m, a => (m,a.2-m*a.1)

/-- Two seeds on a graph through a prescribed center suffice to recover that
graph from the center and one of the seeds, including a center which is a seed. -/
theorem recover (W : Finset Point) (z : Center) (g : Point) (hz : through z g)
    (two : 2 ≤ (W.filter (onGraph g)).card) : ∃ a ∈ W, pencilLine z a = g := by
  classical
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (W.filter (onGraph g)).card)
  obtain ⟨haw,hag⟩ := mem_filter.mp ha
  obtain ⟨hbw,hbg⟩ := mem_filter.mp hb
  cases z with
  | inl p =>
    by_cases h : p = a
    · exact ⟨b,hbw,join_eq p b g (h ▸ ne) hz hbg⟩
    · exact ⟨a,haw,join_eq p a g h hz hag⟩
  | inr m =>
    change g.1 = m at hz
    exact ⟨a,haw,Prod.ext hz.symm (by dsimp [pencilLine]; rw [← hz,hag]; ring)⟩

/-- Count the original carrier indices represented at a fixed witness crossing.
The two lists are the chosen witness graphs of each color through this center. -/
theorem crossing_fiber (P A B F L R : Finset Point)
    (disjoint : Disjoint A B) (aSub : A ⊆ P) (bSub : B ⊆ P)
    (cap : ∀ g, (P.filter (onGraph g)).card ≤ 4)
    (hit : ∀ f ∈ F, ∃ p ∈ A, ∃ q ∈ B, onGraph f p ∧ onGraph f q ∧
      (∃ g ∈ L, onGraph g p) ∧ (∃ h ∈ R, onGraph h q)) :
    F.card ≤ 16 * L.card * R.card := by
  classical
  let covered (D : Finset Point) := D.biUnion fun g => P.filter (onGraph g)
  have budget (D : Finset Point) : (covered D).card ≤ D.card*4 := by
    calc
      _ ≤ ∑ g ∈ D, (P.filter (onGraph g)).card := card_biUnion_le
      _ ≤ ∑ _g ∈ D, 4 := sum_le_sum fun g _ => cap g
      _ = _ := by simp
  have incl : F ⊆ ((covered L) ×ˢ (covered R)).image (fun a => join a.1 a.2) := by
    intro f hf
    obtain ⟨p,hp,q,hq,fp,fq,⟨g,hg,pg⟩,h,hh,qh⟩ := hit f hf
    have ne : p ≠ q := fun e => (Finset.disjoint_left.mp disjoint hp) (e ▸ hq)
    exact mem_image.mpr ⟨(p,q),mem_product.mpr ⟨mem_biUnion.mpr
      ⟨g,hg,mem_filter.mpr ⟨aSub hp,pg⟩⟩,mem_biUnion.mpr
      ⟨h,hh,mem_filter.mpr ⟨bSub hq,qh⟩⟩⟩,join_eq p q f ne fp fq⟩
  calc
    _ ≤ _ := card_le_card incl
    _ ≤ ((covered L) ×ˢ (covered R)).card := card_image_le
    _ = (covered L).card*(covered R).card := card_product ..
    _ ≤ (L.card*4)*(R.card*4) := Nat.mul_le_mul (budget L) (budget R)
    _ = _ := by ring

/-- The bound is uniform over all eligible second-color witnesses. -/
theorem center_budget (P W : Finset Point) (z : Center)
    (cap : ∀ g, (P.filter (onGraph g)).card ≤ 4) :
    (P.filter fun q => ∃ g, through z g ∧ onGraph g q ∧ 2 ≤ (W.filter (onGraph g)).card).card
      ≤ 4 * W.card := by
  classical
  let Q (a : Point) := P.filter (onGraph (pencilLine z a))
  apply le_trans (card_le_card (t := W.biUnion Q) ?_)
  · calc
      _ ≤ ∑ a ∈ W, (Q a).card := card_biUnion_le
      _ ≤ ∑ _a ∈ W, 4 := sum_le_sum fun a _ => cap _
      _ = _ := by simp [Nat.mul_comm]
  · intro q hq
    obtain ⟨hp,g,hz,hg,hw⟩ := mem_filter.mp hq
    obtain ⟨a,ha,eq⟩ := recover W z g hz hw
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hp,eq ▸ hg⟩⟩

/-- Distinct target colors determine the original graph. In particular eight
candidate centers at each first target cost at most 32 |A| |W| carriers. -/
theorem mixed_count (P A B W F : Finset Point) (centers : Point → Finset Center) (k : ℕ)
    (disjoint : Disjoint A B) (sub : B ⊆ P) (cap : ∀ g, (P.filter (onGraph g)).card ≤ 4)
    (size : ∀ p ∈ A, (centers p).card ≤ k)
    (crossing : ∀ f ∈ F, ∃ p ∈ A, ∃ q ∈ B, onGraph f p ∧ onGraph f q ∧
      ∃ z ∈ centers p, ∃ g, through z g ∧ onGraph g q ∧ 2 ≤ (W.filter (onGraph g)).card) :
    F.card ≤ A.card * k * (4 * W.card) := by
  classical
  let Q (z : Center) := P.filter fun q => ∃ g, through z g ∧ onGraph g q ∧
    2 ≤ (W.filter (onGraph g)).card
  let partners (p : Point) := (centers p).biUnion Q
  have budget (p) (hp : p ∈ A) : (partners p).card ≤ k*(4*W.card) := by
    calc
      _ ≤ ∑ z ∈ centers p, (Q z).card := card_biUnion_le
      _ ≤ ∑ _z ∈ centers p, 4*W.card := sum_le_sum fun z _ => center_budget P W z cap
      _ = (centers p).card*(4*W.card) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (size p hp)
  have cover : F ⊆ A.biUnion (fun p => (partners p).image (join p)) := by
    intro f hf
    obtain ⟨p,hp,q,hq,hpf,hqf,z,hz,g,hzg,hgq,hgw⟩ := crossing f hf
    have ne : p ≠ q := fun he => (Finset.disjoint_left.mp disjoint hp) (he ▸ hq)
    exact mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨q,mem_biUnion.mpr
      ⟨z,hz,mem_filter.mpr ⟨sub hq,g,hzg,hgq,hgw⟩⟩,join_eq p q f ne hpf hqf⟩⟩
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ p ∈ A, ((partners p).image (join p)).card := card_biUnion_le
    _ ≤ ∑ _p ∈ A, k*(4*W.card) := sum_le_sum fun p hp => card_image_le.trans (budget p hp)
    _ = _ := by simp [Nat.mul_assoc]

/-- The exact H2 seed-size exponent gives an n^(5/3) bound for fixed k. -/
theorem restricted_cubic_bound (P A B W F : Finset Point)
    (centers : Point → Finset Center) (k : ℕ)
    (disjoint : Disjoint A B) (aSub : A ⊆ P) (bSub : B ⊆ P)
    (seedSize : W.card^3 ≤ P.card^2)
    (cap : ∀ g, (P.filter (onGraph g)).card ≤ 4)
    (size : ∀ p ∈ A, (centers p).card ≤ k)
    (crossing : ∀ f ∈ F, ∃ p ∈ A, ∃ q ∈ B, onGraph f p ∧ onGraph f q ∧
      ∃ z ∈ centers p, ∃ g, through z g ∧ onGraph g q ∧ 2 ≤ (W.filter (onGraph g)).card) :
    F.card ^ 3 ≤ (4*k)^3 * P.card^5 := by
  have h := mixed_count P A B W F centers k disjoint bSub cap size crossing
  calc
    _ ≤ (A.card*k*(4*W.card))^3 := Nat.pow_le_pow_left h 3
    _ = (4*k)^3 * (A.card^3 * W.card^3) := by ring
    _ ≤ (4*k)^3 * (P.card^3 * P.card^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left (card_le_card aSub) _) seedSize)
    _ = _ := by ring

/-- The strict epsilon conclusion of H2 for the carriers satisfying the
additional mixed crossing condition, with any fixed list length k. -/
theorem restricted_H2 (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (P A B W F : Finset Point) (centers : Point → Finset Center),
      N ≤ P.card → Disjoint A B → A ⊆ P → B ⊆ P → W.card^3 ≤ P.card^2 →
      (∀ g, (P.filter (onGraph g)).card ≤ 4) →
      (∀ p ∈ A, (centers p).card ≤ k) →
      (∀ f ∈ F, ∃ p ∈ A, ∃ q ∈ B, onGraph f p ∧ onGraph f q ∧
        ∃ z ∈ centers p, ∃ g, through z g ∧ onGraph g q ∧ 2 ≤ (W.filter (onGraph g)).card) →
      (F.card : ℝ) < ε*(P.card : ℝ)^2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((4*(k : ℝ)/ε)^3)
  refine ⟨N,?_⟩
  intro P A B W F centers large disjoint subA subB seeds cap size hit
  have h := restricted_cubic_bound P A B W F centers k disjoint subA subB seeds cap size hit
  have power : (F.card : ℝ)^3 ≤ (4*(k : ℝ))^3*(P.card : ℝ)^5 := by exact_mod_cast h
  have gt : (4*(k : ℝ)/ε)^3 < (P.card : ℝ) := hN.trans_le (by exact_mod_cast large)
  have npos : 0 < (P.card : ℝ) := lt_of_le_of_lt (by positivity) gt
  rw [div_pow,div_lt_iff₀ (pow_pos hε 3)] at gt
  have ub : (F.card : ℝ)^3 < (ε*(P.card : ℝ)^2)^3 := calc
    _ ≤ _ := power
    _ < ((P.card : ℝ)*ε^3)*(P.card : ℝ)^5 := mul_lt_mul_of_pos_right gt (pow_pos npos 5)
    _ = _ := by ring
  by_contra! bad
  exact ub.not_ge (pow_le_pow_left₀ (by positivity) bad 3)

end MixedPencils
#print axioms MixedPencils.mixed_count

#print axioms MixedPencils.restricted_cubic_bound

#print axioms MixedPencils.crossing_fiber

#print axioms MixedPencils.restricted_H2
