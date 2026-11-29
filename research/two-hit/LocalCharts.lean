import Mathlib

/-! Two independent local charts capture the two endpoints of many distinct
original pairs. The outer edge labels can vary from carrier to carrier. -/
namespace TwoHit
open Finset
open scoped Classical

theorem two_charts {X Y I : Type*} [DecidableEq X] [DecidableEq Y]
    (E : Finset (X × Y)) (C : Finset I) (nonempty : C.Nonempty)
    (L : I → Finset X) (R : I → Finset Y) (t : ℝ) (ht : 0 ≤ t)
    (many : ∀ e ∈ E, t ≤ ((C.filter fun i => e.1 ∈ L i).card : ℝ) ∧
      t ≤ ((C.filter fun i => e.2 ∈ R i).card : ℝ)) :
    ∃ i ∈ C, ∃ j ∈ C, E.card*t^2 ≤ (C.card : ℝ)^2 *
      ((E.filter fun e => e.1 ∈ L i ∧ e.2 ∈ R j).card : ℝ) := by
  classical
  let W := C ×ˢ C
  let hit (e : X × Y) (w : I × I) := e.1 ∈ L w.1 ∧ e.2 ∈ R w.2
  have freq (e : X × Y) (he : e ∈ E) : t^2 ≤ ((W.filter (hit e)).card : ℝ) := by
    have eq : W.filter (hit e) = (C.filter fun i => e.1 ∈ L i) ×ˢ
        (C.filter fun j => e.2 ∈ R j) := by
      ext w
      simp only [W,hit,mem_product,mem_filter]
      tauto
    rw [eq,card_product,Nat.cast_mul,pow_two]
    exact mul_le_mul (many e he).1 (many e he).2 ht (by positivity)
  have flip := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := E) (t := W) hit
  change (∑ e ∈ E, (W.filter (hit e)).card) =
    ∑ w ∈ W, (E.filter fun e => hit e w).card at flip
  have realFlip : (∑ e ∈ E, ((W.filter (hit e)).card : ℝ)) =
      ∑ w ∈ W, ((E.filter fun e => hit e w).card : ℝ) := by exact_mod_cast flip
  obtain ⟨w,hw,top⟩ := exists_max_image W (fun w => (E.filter fun e => hit e w).card)
    (nonempty.product nonempty)
  have bounds (w' : I × I) (hw' : w' ∈ W) : ((E.filter fun e => hit e w').card : ℝ) ≤
      (E.filter fun e => hit e w).card := by exact_mod_cast top w' hw'
  refine ⟨w.1,(mem_product.mp hw).1,w.2,(mem_product.mp hw).2,?_⟩
  have h := (sum_le_sum freq).trans (realFlip.le.trans (sum_le_sum bounds))
  simpa [W,pow_two,hit] using h

/-- A matching at each label makes different neighbors of a fixed vertex
give different charts, even if many charts describe the same curve. -/
theorem local_degree {X Y I Z : Type*} [DecidableEq Z] (E : Finset (X × Y))
    (C : Finset I) (pin : X × Y → I) (endpoint : X × Y → Z) (L : I → Finset Z)
    (cover : ∀ e ∈ E, pin e ∈ C ∧ endpoint e ∈ L (pin e))
    (matching : ∀ e ∈ E, ∀ f ∈ E, endpoint e = endpoint f → pin e = pin f → e = f) (a : Z) :
    (E.filter fun e => endpoint e = a).card ≤ (C.filter fun i => a ∈ L i).card := by
  classical
  apply card_le_card_of_injOn pin
  · intro e he
    obtain ⟨h,hx⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(cover e h).1,hx ▸ (cover e h).2⟩
  · intro e he f hf hpin
    obtain ⟨he,ha⟩ := mem_filter.mp he
    obtain ⟨hf,hb⟩ := mem_filter.mp hf
    exact matching e he f hf (ha.trans hb.symm) hpin

private theorem low_cost {X Y V : Type*} (E : Finset (X × Y)) (t : ℝ) [DecidableEq V] (S : Finset V) (f : X × Y → V)
      (sub : ∀ e ∈ E, f e ∈ S) :
      ((E.filter fun e => ((E.filter fun z => f z = f e).card : ℝ) < t).card : ℝ) ≤
        S.card*max 0 t := by
    classical
    let bad := E.filter fun e => ((E.filter fun z => f z = f e).card : ℝ) < t
    have counting := card_eq_sum_card_fiberwise (s := bad) (t := S) (f := f)
      (fun z hz => sub z (mem_filter.mp hz).1)
    have part (v : V) (_ : v ∈ S) : ((bad.filter fun e => f e = v).card : ℝ) ≤ max 0 t := by
      by_cases h : ((E.filter fun z => f z = v).card : ℝ) < t
      · have inc : bad.filter (fun e => f e = v) ⊆ E.filter (fun e => f e = v) :=
          fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩
        exact (show ((bad.filter fun e => f e = v).card : ℝ) ≤ _ by exact_mod_cast card_le_card inc).trans
          (h.le.trans (le_max_right ..))
      · have em : (bad.filter fun e => f e = v) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro e he
          obtain ⟨hbad,eq⟩ := mem_filter.mp he
          exact h (eq ▸ (mem_filter.mp hbad).2)
        rw [em,card_empty,Nat.cast_zero]
        exact le_max_left ..
    change (bad.card : ℝ) ≤ _
    rw [counting,Nat.cast_sum]
    simpa using sum_le_sum part

/-- Discard low-degree endpoints at the original scale. -/
theorem discard_cost {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (A : Finset X) (B : Finset Y) (E : Finset (X × Y)) (ends : E ⊆ A ×ˢ B) (t : ℝ) :
    let l (a : X) := (E.filter fun e => e.1 = a).card
    let r (b : Y) := (E.filter fun e => e.2 = b).card
    let G := E.filter fun e => t ≤ (l e.1 : ℝ) ∧ t ≤ (r e.2 : ℝ)
    (E.card : ℝ) ≤ G.card + (A.card+B.card : ℕ)*max 0 t := by
  classical
  intro l r G
  have left := low_cost E t A Prod.fst (fun _ he => (mem_product.mp (ends he)).1)
  have right := low_cost E t B Prod.snd (fun _ he => (mem_product.mp (ends he)).2)
  let U := E.filter fun e => (l e.1 : ℝ) < t
  let V := E.filter fun e => (r e.2 : ℝ) < t
  have inc : E ⊆ G ∪ U ∪ V := by
    intro e he
    simp only [G,U,V,mem_filter,mem_union]
    by_cases h : t ≤ (l e.1 : ℝ) <;> by_cases k : t ≤ (r e.2 : ℝ) <;> grind
  have cost : E.card ≤ G.card + U.card + V.card :=
    (card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  change (U.card : ℝ) ≤ _ at left
  change (V.card : ℝ) ≤ _ at right
  have realCost : (E.card : ℝ) ≤ G.card + U.card + V.card := by exact_mod_cast cost
  push_cast
  linarith only [realCost,left,right]
/-- Lift a dense union of pinned submatchings, each covered on both sides by
its own charts, to two fixed charts on a quadratic family of original edges. -/
theorem fixed_charts {X Y I : Type*} [DecidableEq X] [DecidableEq Y]
    (A : Finset X) (B : Finset Y) (E : Finset (X × Y)) (C : Finset I)
    (n : ℕ) (npos : 0 < n) (sides : A.card+B.card ≤ n) (pins : C.card ≤ n)
    (β : ℝ) (bp : 0 < β) (dense : β*(n:ℝ)^2 ≤ E.card) (ends : E ⊆ A ×ˢ B)
    (pin : X × Y → I) (L : I → Finset X) (R : I → Finset Y)
    (cover : ∀ e ∈ E, pin e ∈ C ∧ e.1 ∈ L (pin e) ∧ e.2 ∈ R (pin e))
    (left : ∀ e ∈ E, ∀ f ∈ E, e.1 = f.1 → pin e = pin f → e = f)
    (right : ∀ e ∈ E, ∀ f ∈ E, e.2 = f.2 → pin e = pin f → e = f) :
    ∃ i ∈ C, ∃ j ∈ C, β^3/8*(n:ℝ)^2 ≤
      ((E.filter fun e => e.1 ∈ L i ∧ e.2 ∈ R j).card : ℝ) := by
  classical
  have np : (0:ℝ) < n := by exact_mod_cast npos
  have pos : 0 < E.card := by
    exact_mod_cast (show (0:ℝ) < E.card by exact (mul_pos bp (sq_pos_of_pos np)).trans_le dense)
  obtain ⟨z,hz⟩ := card_pos.mp pos
  let t : ℝ := β*n/2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let l (a : X) := (E.filter fun e => e.1 = a).card
  let r (b : Y) := (E.filter fun e => e.2 = b).card
  let G := E.filter fun e => t ≤ (l e.1 : ℝ) ∧ t ≤ (r e.2 : ℝ)
  have cost := discard_cost A B E ends t
  change (E.card : ℝ) ≤ G.card + ((A.card+B.card : ℕ) : ℝ)*max 0 t at cost
  have loss : ((A.card+B.card : ℕ) : ℝ)*t ≤ (n:ℝ)*t := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast sides) ht
  rw [max_eq_right ht] at cost
  have enough : β*(n:ℝ)^2/2 ≤ G.card := by
    dsimp [t] at loss
    dsimp [t] at cost
    linarith only [cost,loss,dense]
  have both (e) (he : e ∈ G) : t ≤ ((C.filter fun i => e.1 ∈ L i).card : ℝ) ∧
      t ≤ ((C.filter fun i => e.2 ∈ R i).card : ℝ) := by
    obtain ⟨_,ha,hb⟩ := mem_filter.mp he
    refine ⟨ha.trans ?_,hb.trans ?_⟩
    · exact_mod_cast local_degree E C pin Prod.fst L (fun f hf => ⟨(cover f hf).1,(cover f hf).2.1⟩) left e.1
    · exact_mod_cast local_degree E C pin Prod.snd R (fun f hf => ⟨(cover f hf).1,(cover f hf).2.2⟩) right e.2
  obtain ⟨i,hi,j,hj,hij⟩ := two_charts G C ⟨pin z,(cover z hz).1⟩ L R t ht both
  let S := E.filter fun e => e.1 ∈ L i ∧ e.2 ∈ R j
  have inc : G.filter (fun e => e.1 ∈ L i ∧ e.2 ∈ R j) ⊆ S := by
    intro e he
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩
  have upper := mul_le_mul (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ C.card)
    (show (C.card : ℝ) ≤ n by exact_mod_cast pins) 2)
    (show ((G.filter fun e => e.1 ∈ L i ∧ e.2 ∈ R j).card : ℝ) ≤ S.card by exact_mod_cast card_le_card inc)
    (by positivity) (by positivity)
  have bound := (mul_le_mul_of_nonneg_right enough (sq_nonneg t)).trans (hij.trans upper)
  refine ⟨i,hi,j,hj,?_⟩
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos np)).mp
  change (n:ℝ)^2 * _ ≤ (n:ℝ)^2 * (S.card : ℝ)
  dsimp [t] at bound
  linarith only [bound]

/-- The common zero set has degree at most twice the local degree. Its two
zeros are endpoints of a distinct original edge, with the same denominator n. -/
theorem single_zero_set (A B : Finset (Fin 2 → ℝ)) (E : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    {I : Type*} (C : Finset I) (n d : ℕ) (npos : 0 < n)
    (sides : A.card+B.card ≤ n) (pins : C.card ≤ n) (β : ℝ) (bp : 0 < β)
    (dense : β*(n:ℝ)^2 ≤ E.card) (ends : E ⊆ A ×ˢ B) (pin : (Fin 2 → ℝ) × (Fin 2 → ℝ) → I)
    (F G : I → MvPolynomial (Fin 2) ℝ)
    (forms : ∀ i ∈ C, F i ≠ 0 ∧ G i ≠ 0 ∧ (F i).totalDegree ≤ d ∧ (G i).totalDegree ≤ d)
    (localZeros : ∀ e ∈ E, pin e ∈ C ∧ MvPolynomial.eval e.1 (F (pin e)) = 0 ∧
      MvPolynomial.eval e.2 (G (pin e)) = 0)
    (left : ∀ e ∈ E, ∀ f ∈ E, e.1 = f.1 → pin e = pin f → e = f)
    (right : ∀ e ∈ E, ∀ f ∈ E, e.2 = f.2 → pin e = pin f → e = f) :
    ∃ H : MvPolynomial (Fin 2) ℝ, H ≠ 0 ∧ H.totalDegree ≤ 2*d ∧ β^3/8*(n:ℝ)^2 ≤
      ((E.filter fun e => MvPolynomial.eval e.1 H = 0 ∧ MvPolynomial.eval e.2 H = 0).card : ℝ) := by
  classical
  let L (i : I) := A.filter fun a => MvPolynomial.eval a (F i) = 0
  let R (i : I) := B.filter fun b => MvPolynomial.eval b (G i) = 0
  have cover (e) (he : e ∈ E) : pin e ∈ C ∧ e.1 ∈ L (pin e) ∧ e.2 ∈ R (pin e) := by
    obtain ⟨hc,ha,hb⟩ := localZeros e he
    obtain ⟨a,b⟩ := mem_product.mp (ends he)
    exact ⟨hc,mem_filter.mpr ⟨a,ha⟩,mem_filter.mpr ⟨b,hb⟩⟩
  obtain ⟨i,hi,j,hj,many⟩ := fixed_charts A B E C n npos sides pins β bp dense ends pin L R cover left right
  refine ⟨F i*G j,mul_ne_zero (forms i hi).1 (forms j hj).2.1,?_,many.trans ?_⟩
  · exact (MvPolynomial.totalDegree_mul ..).trans
      ((Nat.add_le_add (forms i hi).2.2.1 (forms j hj).2.2.2).trans (by omega))
  · have inc : (E.filter fun e => e.1 ∈ L i ∧ e.2 ∈ R j) ⊆ E.filter (fun e =>
        MvPolynomial.eval e.1 (F i*G j) = 0 ∧ MvPolynomial.eval e.2 (F i*G j) = 0) := by
      intro e he
      obtain ⟨he,ha,hb⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨he,by simp [map_mul,(mem_filter.mp ha).2],by simp [map_mul,(mem_filter.mp hb).2]⟩
    exact_mod_cast card_le_card inc

end TwoHit
#print axioms TwoHit.single_zero_set
