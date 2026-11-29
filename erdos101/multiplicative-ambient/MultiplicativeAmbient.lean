import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2
import Mathlib

/-! Rigidity of the six-term cross-ratio equation inside a fixed pattern of
vanishing subsums. All results here use the pinned Erdős 101 environment. -/
namespace Erdos101MultiplicativeAmbient

private noncomputable def single (v t : ℝ) : ℝ := if t = v then 1 else 0

private def Six (A B C a b c d x y z w : ℝ) : Prop :=
  ∀ f : ℝ → ℝ,
    A*(a*b*f (x*y) + c*d*f (z*w)) +
    B*(a*c*f (x*z) + b*d*f (y*w)) +
    C*(a*d*f (x*w) + b*c*f (y*z)) = 0

private lemma sorted_rigidity {A B C a b c d x y z w : ℝ}
    (hA : A ≠ 0) (hC : C ≠ 0) (hs : A+B+C=0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hdb : d ≠ b) (hdc : d ≠ c)
    (hop : b+c ≠ 0) (hx : 0<x) (hxy : x≤y) (hyz : y≤z) (hzw : z≤w)
    (h : Six A B C a b c d x y z w) : x = w := by
  have hy : 0<y := lt_of_lt_of_le hx hxy
  have hz : 0<z := lt_of_lt_of_le hy hyz
  have hw : 0<w := lt_of_lt_of_le hz hzw
  have mid : y=z := by
    by_contra hn
    have hlt := lt_of_le_of_ne hyz hn
    have xz := mul_lt_mul_of_pos_left hlt hx
    have xw := mul_lt_mul_of_pos_left (lt_of_lt_of_le hlt hzw) hx
    have yz := lt_of_lt_of_le xz (mul_le_mul_of_nonneg_right hxy hz.le)
    have yw := lt_of_lt_of_le xw (mul_le_mul_of_nonneg_right hxy hw.le)
    have zw := lt_of_lt_of_le yw (mul_le_mul_of_nonneg_right hyz hw.le)
    have eqn := h (single (x*y))
    simp [single, ne_of_gt xz, ne_of_gt xw, ne_of_gt yz, ne_of_gt yw,
      ne_of_gt zw, hA, ha, hb] at eqn
  subst z
  rcases eq_or_lt_of_le hxy with rfl | hleft
  · rcases eq_or_lt_of_le hzw with rfl | hright
    · rfl
    · have t := mul_lt_mul_of_pos_left hright hx
      have lo := h (single (x*x))
      have hi := h (single (x*w))
      simp [single, ne_of_gt t, ne_of_lt t] at lo hi
      have zero : C*(a-b)*(a-c) = 0 := by
        apply (mul_eq_zero.mp ?_).resolve_left hd
        linear_combination d*lo + a*hi - d*(a*b+a*c)*hs
      exact False.elim ((mul_ne_zero (mul_ne_zero hC (sub_ne_zero.mpr hab))
        (sub_ne_zero.mpr hac)) zero)
  · rcases eq_or_lt_of_le hzw with rfl | hright
    · have t := mul_lt_mul_of_pos_right hleft hy
      have lo := h (single (x*y))
      have hi := h (single (y*y))
      simp [single, ne_of_gt t, ne_of_lt t] at lo hi
      have zero : C*(d-b)*(d-c) = 0 := by
        apply (mul_eq_zero.mp ?_).resolve_left ha
        linear_combination a*hi + d*lo - a*(d*b+d*c)*hs
      exact False.elim ((mul_ne_zero (mul_ne_zero hC (sub_ne_zero.mpr hdb))
        (sub_ne_zero.mpr hdc)) zero)
    · have lt₁ := mul_lt_mul_of_pos_left hright hx
      have lt₂ := mul_lt_mul_of_pos_right hleft hy
      have lt₃ := mul_lt_mul_of_pos_right hleft hw
      have lt₄ := mul_lt_mul_of_pos_left hright hy
      have lt₅ := lt_trans lt₁ lt₃
      have lo := h (single (x*y))
      have hi := h (single (y*w))
      simp [single, ne_of_gt lt₁, ne_of_gt lt₂, ne_of_gt lt₅] at lo
      simp [single, ne_of_lt lt₃, ne_of_lt lt₄, ne_of_lt lt₅] at hi
      have zero : C*(b+c)=0 := by
        apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero ha hd)
        linear_combination a*d*(b+c)*hs - d*lo - a*hi
      exact False.elim ((mul_ne_zero hC hop) zero)


abbrev Quad := Fin 4 → ℝ

private def products (p : Quad) : Fin 6 → ℝ :=
  ![p 0*p 1, p 2*p 3, p 0*p 2, p 1*p 3, p 0*p 3, p 1*p 2]

/-- Three complementary pairings in the cleared R7 cross-ratio identity. -/
theorem cross_equation (a b c d r : ℝ) :
    (d-c)*(b-a)-r*((d-a)*(b-c)) =
      r*(a*b+c*d)+(1-r)*(a*c+b*d)-(a*d+b*c) := by ring

/-- The normalized summand ratios for one partition of the six products.
Each block has its own scale in a realization. -/
structure Pattern where
  A : ℝ
  B : ℝ
  C : ℝ
  block : Fin 6 → Fin 6
  factor : Fin 6 → ℝ

private def Pattern.coeff (s : Pattern) : Fin 6 → ℝ := ![s.A,s.A,s.B,s.B,s.C,s.C]

def Pattern.Fits (s : Pattern) (p : Quad) : Prop :=
  s.A ≠ 0 ∧ s.C ≠ 0 ∧ s.A+s.B+s.C = 0 ∧
  (∀ j : Fin 6, (∑ i ∈ Finset.univ.filter (fun i => s.block i=j), s.coeff i*s.factor i)=0) ∧
  ∃ μ : Fin 6 → ℝ, (∀ j, μ j ≠ 0) ∧ ∀ i, products p i = s.factor i * μ (s.block i)

private theorem common_balance {s : Pattern} {p q : Quad} (hp : s.Fits p)
    (hq : s.Fits q) (hn : ∀ i, p i ≠ 0) :
    let w := fun i => q i / p i
    Six s.A s.B s.C (p 0) (p 1) (p 2) (p 3) (w 0) (w 1) (w 2) (w 3) := by
  obtain ⟨_,_,_,hzero,μ,hμ,hp⟩ := hp
  obtain ⟨_,_,_,_,ν,_,hq⟩ := hq
  let w := fun i => q i / p i
  have hprod (i : Fin 6) : products p i ≠ 0 := by
    fin_cases i <;> simp [products, hn]
  have hratio (i : Fin 6) : products w i = ν (s.block i) / μ (s.block i) := by
    have he : products w i = products q i / products p i := by
      fin_cases i <;> simp [products, w, div_mul_div_comm]
    rw [he, div_eq_div_iff (hprod i) (hμ _), hp i, hq i]
    ring
  change Six s.A s.B s.C (p 0) (p 1) (p 2) (p 3) (w 0) (w 1) (w 2) (w 3)
  intro f
  let g := fun j => μ j * f (ν j / μ j)
  have sum0 : (∑ i, s.coeff i * products p i * f (products w i)) = 0 := by
    calc
      _ = ∑ i, (s.coeff i * s.factor i) * g (s.block i) := Finset.sum_congr rfl
        (fun i _ => by rw [hp i,hratio]; dsimp [g]; ring)
      _ = ∑ j, ∑ i ∈ Finset.univ.filter (fun i => s.block i=j),
              (s.coeff i*s.factor i) * g (s.block i) := by
            symm
            exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        calc
          _ = ∑ i ∈ Finset.univ.filter (fun i => s.block i=j), (s.coeff i*s.factor i)*g j :=
            Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])
          _ = 0 := by rw [← Finset.sum_mul, hzero j, zero_mul]
  rw [Fin.sum_univ_six] at sum0
  change s.A*(p 0*p 1)*f (w 0*w 1) + s.A*(p 2*p 3)*f (w 2*w 3)
    + s.B*(p 0*p 2)*f (w 0*w 2) + s.B*(p 1*p 3)*f (w 1*w 3)
    + s.C*(p 0*p 3)*f (w 0*w 3) + s.C*(p 1*p 2)*f (w 1*w 2) = 0 at sum0
  linear_combination sum0

/-- Collecting a pattern for every order of the marks allows the weight
multipliers to be put in increasing order. There are only 24 orders. -/
abbrev Signature := Equiv.Perm (Fin 4) → Pattern

def Represents (s : Signature) (p : Quad) : Prop :=
  ∀ σ, (s σ).Fits (p ∘ σ)

/-- Once one abscissa, the signs, and the normalized unit-equation data are
fixed, an ordered quadruple with distinct absolute abscissas is unique. -/
theorem anchored_unique {s : Signature} {p q : Quad} (hp : Represents s p)
    (hq : Represents s q) (hn : ∀ i, p i ≠ 0)
    (habs : Function.Injective (fun i => |p i|))
    (hsgn : ∀ i, 0 < q i / p i) (j : Fin 4) (hj : q j = p j) : q = p := by
  let w : Quad := fun i => q i / p i
  let σ := Tuple.sort w
  have mono : Monotone (w ∘ σ) := Tuple.monotone_sort w
  have diff (i l : Fin 4) (hne : i ≠ l) : p (σ i) ≠ p (σ l) := by
    intro he
    exact hne (σ.injective (habs (congrArg abs he)))
  have hop : p (σ 1) + p (σ 2) ≠ 0 := by
    intro he
    have hh : p (σ 1) = -(p (σ 2)) := by linarith
    have hab : |p (σ 1)| = |p (σ 2)| := by rw [hh,abs_neg]
    exact (by decide : (1 : Fin 4) ≠ 2) (σ.injective (habs hab))
  have bal := common_balance (hp σ) (hq σ) (fun i => hn (σ i))
  have ends : w (σ 0) = w (σ 3) :=
    sorted_rigidity (hp σ).1 (hp σ).2.1 (hp σ).2.2.1
      (hn _) (hn _) (hn _) (diff 0 1 (by decide)) (diff 0 2 (by decide))
      (diff 3 1 (by decide)) (diff 3 2 (by decide)) hop (hsgn _)
      (mono (show (0 : Fin 4) ≤ 1 by decide)) (mono (show (1 : Fin 4) ≤ 2 by decide))
      (mono (show (2 : Fin 4) ≤ 3 by decide)) bal
  have constant (i : Fin 4) : w i = w (σ 0) := by
    obtain ⟨k,rfl⟩ := σ.surjective i
    have h₁ : w (σ 0) ≤ w (σ k) := mono (Fin.zero_le _)
    have h₂ : w (σ k) ≤ w (σ 3) := mono (Fin.le_last _)
    linarith
  have one : w j = 1 := by simp [w,hj,hn]
  funext i
  have hh : w i = 1 := (constant i).trans ((constant j).symm.trans one)
  exact (div_eq_one_iff_eq (hn i)).mp hh

open EuclideanGeometry
open scoped Classical Finset

/-- Count actual R7 carriers. For each anchor, K bounds the number of available
signatures. The vertical fibers of the marked set have size at most m. -/
theorem regular_carrier_bound
    (X : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²))
    (pts : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²)
    (tag : AffineSubspace ℝ ℝ² → Signature) (pack : ℝ² → Finset Signature)
    (m K : ℕ) (hcap : ∀ t : ℝ, (X.filter (fun p => p 0 = t)).card ≤ m)
    (hK : ∀ d ∈ X, (pack d).card ≤ K)
    (hline : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (X : Set ℝ²))
    (hpts : ∀ L ∈ F, ∀ i, pts L i ∈ X ∧ pts L i ∈ L)
    (hn : ∀ L ∈ F, ∀ i, pts L i 0 ≠ 0)
    (habs : ∀ L ∈ F, Function.Injective (fun i => |pts L i 0|))
    (htags : ∀ L ∈ F, tag L ∈ pack (pts L 3))
    (hfit : ∀ L ∈ F, Represents (tag L) (fun i => pts L i 0)) :
    F.card ≤ (m * (K * 16)) * X.card := by
  classical
  let anchor := fun L => pts L 3
  let code := fun L => (tag L, fun i : Fin 4 => decide (0 < pts L i 0))
  apply Finset.card_le_mul_card_image_of_maps_to (f := anchor) (fun L hL => (hpts L hL 3).1)
  intro d hd
  let D := F.filter (fun L => anchor L = d)
  let T := (pack d) ×ˢ (Finset.univ : Finset (Fin 4 → Bool))
  have code_mem (L) (hL : L ∈ D) : code L ∈ T := by
    obtain ⟨hl,he⟩ := Finset.mem_filter.mp hL
    exact Finset.mem_product.mpr ⟨he ▸ htags L hl, Finset.mem_univ _⟩
  have hD : D.card ≤ m * T.card := by
    apply Finset.card_le_mul_card_image_of_maps_to code_mem
    intro t _
    let S := D.filter (fun L => code L = t)
    by_cases he : S.Nonempty
    · obtain ⟨M,hM⟩ := he
      have info (L) (hL : L ∈ S) : L ∈ F ∧ anchor L = d ∧ code L = t := by
        obtain ⟨hD,hcode⟩ := Finset.mem_filter.mp hL
        exact ⟨(Finset.mem_filter.mp hD).1,(Finset.mem_filter.mp hD).2,hcode⟩
      have hM' := info M hM
      have coords (L) (hL : L ∈ S) (i : Fin 4) : pts L i 0 = pts M i 0 := by
        obtain ⟨hF,hanc,hcode⟩ := info L hL
        have eqcode := hcode.trans hM'.2.2.symm
        have ht : tag L = tag M := congrArg Prod.fst eqcode
        have hs (k : Fin 4) : (0 < pts L k 0) ↔ (0 < pts M k 0) := by
          have hh := congrFun (congrArg Prod.snd eqcode) k
          simpa [code] using hh
        have pos (k) : 0 < pts L k 0 / pts M k 0 := by
          by_cases hpos : 0 < pts L k 0
          · exact div_pos hpos ((hs k).mp hpos)
          · exact div_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt hpos) (hn L hF k))
              (lt_of_le_of_ne (le_of_not_gt (fun h => hpos ((hs k).mpr h))) (hn M hM'.1 k))
        have hj : pts L 3 = pts M 3 := hanc.trans hM'.2.1.symm
        exact congrFun (anchored_unique (hfit M hM'.1) (ht ▸ hfit L hF)
          (hn M hM'.1) (habs M hM'.1) pos 3 (congrArg (fun p : ℝ² => p 0) hj)) i
      refine le_trans (Finset.card_le_card_of_injOn (fun L => pts L 0)
        (t := X.filter (fun p => p 0 = pts M 0 0)) ?_ ?_) (hcap _)
      · intro L hL
        exact Finset.mem_filter.mpr ⟨(hpts L (info L hL).1 0).1, coords L hL 0⟩
      · intro L hL J hJ heq
        have hl := info L hL
        have hj := info J hJ
        change pts L 0 = pts J 0 at heq
        have ha : pts L 3 = pts J 3 := hl.2.1.trans hj.2.1.symm
        have ne : pts L 3 ≠ pts L 0 := by
          intro hh
          exact (by decide : (3 : Fin 4) ≠ 0)
            (habs L hl.1 (congrArg (fun p : ℝ² => |p 0|) hh))
        have h₁ := OMA.R_Erdos101_erdos_101_R7.line_through (hline L hl.1)
          (hpts L hl.1 3).2 (hpts L hl.1 0).2 ne
        have h₂ := OMA.R_Erdos101_erdos_101_R7.line_through (hline J hj.1)
          (p := pts L 3) (q := pts L 0) (ha ▸ (hpts J hj.1 3).2)
          (heq ▸ (hpts J hj.1 0).2) ne
        exact h₁.symm.trans h₂
    · change S.card ≤ m
      simp [Finset.not_nonempty_iff_eq_empty.mp he]
  change D.card ≤ _
  apply hD.trans
  apply Nat.mul_le_mul_left
  simpa [T, Finset.card_product, Fintype.card_fun] using Nat.mul_le_mul_right 16 (hK d hd)

/-- The vertical fiber bound follows from the original no-five assumption. -/
theorem vertical_cap (X : Finset ℝ²) (hnc : NonCollinearFor 5 (X : Set ℝ²)) (t : ℝ) :
    (X.filter (fun p => p 0 = t)).card ≤ 4 := by
  classical
  by_contra! h
  obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  apply hnc (S : Set ℝ²) (fun p hp => (Finset.mem_filter.mp (hS hp)).1) S.finite_toSet
    (by simpa using hc)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨EuclideanSpace.single 0 t, EuclideanSpace.single 1 (1 : ℝ), ?_⟩
  intro p hp
  refine ⟨p 1, ?_⟩
  have he := (Finset.mem_filter.mp (hS hp)).2
  ext i
  fin_cases i <;> simp [he]

/-- A zero abscissa or an opposite pair yields at most eight carriers per
mark in aggregate. Both cases use one specified abscissa for a partner. -/
theorem exceptional_carrier_bound
    (X : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²))
    (hnc : NonCollinearFor 5 (X : Set ℝ²))
    (hw : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (X : Set ℝ²) ∧
      ∃ p ∈ X, ∃ q ∈ X, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ (q 0 = 0 ∨ q 0 = -p 0)) :
    F.card ≤ 8 * X.card := by
  classical
  let partners := fun p : ℝ² => (X.filter (fun q => q 0 = 0)) ∪ (X.filter (fun q => q 0 = -p 0))
  let joins := fun p => (partners p).image (fun q => line[ℝ, p, q])
  have sub : F ⊆ X.biUnion joins := by
    intro L hL
    obtain ⟨h4,p,hp,q,hq,hlp,hlq,hne,hor⟩ := hw L hL
    apply Finset.mem_biUnion.mpr
    refine ⟨p,hp, Finset.mem_image.mpr ⟨q,?_,
      OMA.R_Erdos101_erdos_101_R7.line_through h4 hlp hlq hne⟩⟩
    rcases hor with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq,h⟩)
  calc
    F.card ≤ _ := Finset.card_le_card sub
    _ ≤ ∑ p ∈ X, (joins p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ X, 8 := by
      apply Finset.sum_le_sum
      intro p _
      exact Finset.card_image_le.trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (vertical_cap X hnc 0) (vertical_cap X hnc (-p 0))))
    _ = _ := by simp [mul_comm]

#print axioms vertical_cap
#print axioms exceptional_carrier_bound

#print axioms cross_equation
#print axioms anchored_unique
#print axioms regular_carrier_bound

end Erdos101MultiplicativeAmbient
