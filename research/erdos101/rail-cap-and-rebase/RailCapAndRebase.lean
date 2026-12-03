import Mathlib

/-! Finite bounds and algebra used in the two-grid obstruction and the acnodal
pencil test. The geometric cubic intersection and density theorems are in the note. -/

namespace RailCapAndRebase

abbrev Cell := Fin 4 × Fin 4

private def outerChain : Finset Cell :=
  {(0,0), (0,1), (0,2), (0,3), (1,3), (2,3), (3,3)}

private def innerChain : Finset Cell :=
  {(1,0), (1,1), (1,2), (2,2), (3,2)}

private def remaining : Finset Cell := {(2,0), (2,1), (3,1), (3,0)}

private def Comparable (S : Finset Cell) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S,
    (e.1 ≤ f.1 ∧ e.2 ≤ f.2) ∨ (f.1 ≤ e.1 ∧ f.2 ≤ e.2)

private theorem chain_limit (A C : Fin 4 → ℝ) (ha : StrictMono A) (hc : StrictMono C)
    (U S : Finset Cell) (T : Finset ℝ) (hS : Comparable S)
    (marked : ∀ e ∈ U, A e.1 + C e.2 ∈ T) : (U ∩ S).card ≤ T.card := by
  apply Finset.card_le_card_of_injOn (fun e : Cell => A e.1 + C e.2)
  · intro e he
    exact marked e (Finset.mem_inter.mp he).1
  · intro e he f hf same
    have ordered (x y : Cell) (ord : x.1 ≤ y.1 ∧ x.2 ≤ y.2)
        (eqs : A x.1 + C x.2 = A y.1 + C y.2) : x = y := by
      rcases lt_or_eq_of_le ord.1 with lt | eq
      · exact False.elim ((add_lt_add_of_lt_of_le (ha lt) (hc.monotone ord.2)).ne eqs)
      · exact Prod.ext eq (hc.injective (add_left_cancel (eq ▸ eqs)))
    rcases hS e (Finset.mem_inter.mp he).2 f (Finset.mem_inter.mp hf).2 with h | h
    · exact ordered e f h same
    · exact (ordered f e h same.symm).symm

/-- At most twelve pairs in an ordered four-by-four array take one of four sums. -/
theorem four_station_sums (A C : Fin 4 → ℝ) (ha : StrictMono A) (hc : StrictMono C)
    (U : Finset Cell) (T : Finset ℝ) (ht : T.card ≤ 4)
    (marked : ∀ e ∈ U, A e.1 + C e.2 ∈ T) : U.card ≤ 12 := by
  have first := chain_limit A C ha hc U outerChain T (by unfold Comparable; decide +kernel) marked
  have second := chain_limit A C ha hc U innerChain T (by unfold Comparable; decide +kernel) marked
  have cover : U ⊆ (U ∩ outerChain) ∪ (U ∩ innerChain) ∪ remaining := by
    intro e he
    have cases := (by decide +kernel :
      ∀ x : Cell, x ∈ outerChain ∨ x ∈ innerChain ∨ x ∈ remaining) e
    simpa only [Finset.mem_union, Finset.mem_inter, he, true_and, or_assoc] using cases
  have bound := Finset.card_le_card cover
  have left := Finset.card_union_le (U ∩ outerChain) (U ∩ innerChain)
  have total := Finset.card_union_le ((U ∩ outerChain) ∪ (U ∩ innerChain)) remaining
  have four : remaining.card = 4 := by decide
  omega

theorem station_sum (l u t : ℝ) :
    u + ((6*l-1)*u + 6*t) = 2*(3*(l*u+t)) := by ring

theorem first_strip (l u t D i j : ℝ) (hl : l ≠ 0) :
    3*(l*(u+j*D/l)+(t+i*D)) = 3*(l*u+t)+3*D*(i+j) := by
  field_simp
  ring

theorem second_strip (l u t D i j : ℝ) (hl : 6*l-1 ≠ 0) :
    (6*l-1)*(u+j*(6*D)/(6*l-1))+6*(t+i*D) =
      (6*l-1)*u+6*t+6*D*(i+j) := by
  field_simp
  ring

inductive Mark where
  | row (index : ℕ) | col (index : ℕ) | output (index : ℕ)
  deriving DecidableEq

private def seeds : List Mark :=
  [.row 0,.row 1,.row 2,.row 3,.col 0,.col 1,.col 2,.output 1,.output 2]

private def strip : List Mark :=
  (List.range 9).map Mark.row ++ (List.range 5).map Mark.col ++
    (List.range 11).map (fun i => Mark.output (i+1))

private def nine (u v : ℕ) : List Mark :=
  [0,1,2].flatMap fun i => [Mark.row (u+i), Mark.col (v+i), Mark.output (u+v+1+i)]

private abbrev Step := ℕ × ℕ × Mark

private def exchanges : List Step :=
  [(0,0,.output 3),(1,0,.output 4),(0,1,.col 3),(1,1,.output 5),
   (2,0,.row 4),(2,1,.output 6),(0,2,.col 4),(2,2,.output 7),
   (3,0,.row 5),(3,2,.output 8),(4,0,.row 6),(4,2,.output 9),
   (5,0,.row 7),(5,2,.output 10),(6,0,.row 8),(6,2,.output 11)]

private def valid (known : List Mark) : List Step → Bool
  | [] => decide (∀ m ∈ strip, m ∈ known)
  | (u,v,m) :: rest =>
    decide (u+2 < 9 ∧ v+2 < 5 ∧ m ∈ nine u v ∧
      ∀ a ∈ nine u v, a ≠ m → a ∈ known) && valid (m::known) rest

/-- The eight-of-nine cubic rule on the named subgrids propagates nine seeds
to all nine rows, five columns and eleven inner outputs of a nine-by-five strip. -/
theorem force_strip (V : Mark → Prop) (seed : ∀ m ∈ seeds, V m)
    (exchange : ∀ u v, u+2 < 9 → v+2 < 5 → ∀ m ∈ nine u v,
      (∀ a ∈ nine u v, a ≠ m → V a) → V m) : ∀ m ∈ strip, V m := by
  have go (ss : List Step) (known : List Mark) (ok : valid known ss = true)
      (h : ∀ m ∈ known, V m) : ∀ m ∈ strip, V m := by
    induction ss generalizing known with
    | nil => exact fun m hm => h m (of_decide_eq_true ok m hm)
    | cons step tail ih =>
      obtain ⟨u,v,m⟩ := step
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨hu,hv,hm,hprev⟩,hrest⟩ := ok
      have newMark := exchange u v hu hv m hm (fun a ha ne => h _ (hprev a ha ne))
      apply ih (m::known) hrest
      intro a ha
      rcases List.mem_cons.mp ha with rfl | old
      · exact newMark
      · exact h a old
  exact go exchanges seeds (by decide +kernel) seed

/-- Affine determinant for three parameters of the real acnodal cubic. -/
theorem acnodal_secant (p q r : ℝ) :
    (1+p^2)*(q*(1+q^2)-r*(1+r^2)) +
    (1+q^2)*(r*(1+r^2)-p*(1+p^2)) +
    (1+r^2)*(p*(1+p^2)-q*(1+q^2)) =
      -(p-q)*(p-r)*(q-r)*(p*q+p*r+q*r-1) := by ring

open Polynomial in
/-- More than d+e matched parameters force identity of the two rational maps
after cross multiplication. This statement includes matches at target poles. -/
theorem pencil_identity {K : Type*} [Field K] (A B C D : K[X])
    {d e : ℕ} (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ d)
    (hC : C.natDegree ≤ e) (hD : D.natDegree ≤ e) (S : Finset K)
    (rich : d+e < S.card)
    (matched : ∀ z ∈ S, A.eval z * D.eval z = B.eval z * C.eval z) :
    A*D = B*C := by
  by_contra ne
  have roots : S.val ⊆ (A*D-B*C).roots := by
    intro z hz
    apply (mem_roots (sub_ne_zero.mpr ne)).mpr
    simpa [IsRoot, sub_eq_zero] using matched z hz
  have deg : (A*D-B*C).natDegree ≤ d+e :=
    (natDegree_sub_le ..).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add hA hD))
      (natDegree_mul_le.trans (Nat.add_le_add hB hC)))
  exact (Nat.not_lt_of_ge ((card_le_degree_of_subset_roots roots).trans deg)) rich

/-- A chord triple and its three translated marks can both be generic chord
triples only at a three-torsion multiplier. -/
theorem translated_chord {h x y z : ℂ} (original : x*y*z=1)
    (translated : (h*x)*(h*y)*(h*z)=1) : h^3=1 := by
  calc
    h^3 = h^3*(x*y*z) := by rw [original, mul_one]
    _ = (h*x)*(h*y)*(h*z) := by ring
    _ = 1 := translated

/-- Projection through smooth points p,q agrees on a translated generic
residual pair only if the centers obey the degree-two condition. -/
theorem translated_pair {h p q x y : ℂ} (original : p*x*y=1)
    (translated : q*(h*x)*(h*y)=1) : p=q*h^2 := by
  calc
    p = p*(q*(h*x)*(h*y)) := by rw [translated, mul_one]
    _ = q*h^2*(p*x*y) := by ring
    _ = q*h^2 := by rw [original, mul_one]

/-- In an additive chart four actual outputs coincide as required on their
respective legs. Inputs of the partial row maps are indexed by the base row. -/
theorem rebased_square {G X : Type*} [AddCommGroup G] (label : G → X)
    (a u b c : G) :
    (label (-(a+b+u)) = label (-(a+(u+b)))) ∧
    (label (-(a+c+u)) = label (-(a+(u+c)))) ∧
    (label (-(a+b+(u+c))) = label (-(a+c+(u+b)))) := by
  constructor
  · congr 2
    abel
  constructor <;> congr 2 <;> abel

/-- The 0,5 minor of a rank-one tensor in the calibrated two-dimensional
kernel forces the coefficient of its second generator to vanish. -/
theorem rank_one_center_kernel (p q : Fin 6 → ℂ) (k : ℂ)
    (corner : p 0*q 0=0) (top : p 0*q 5=4*k) (side : p 5*q 0=4*k) : k=0 := by
  have sq : (4*k)*(4*k)=0 := by
    calc
      (4*k)*(4*k) = (p 0*q 5)*(p 5*q 0) := by rw [top, side]
      _ = (p 0*q 0)*(p 5*q 5) := by ring
      _ = 0 := by rw [corner, zero_mul]
  have zero : 4*k=0 := (mul_eq_zero.mp sq).elim id id
  exact (mul_eq_zero.mp zero).resolve_left (by norm_num)

/-- The commuting equation in the affine-group control holds over any field. -/
theorem affine_commutation {K : Type*} [Field K] (v t w s : K) :
    v*s+t=w*t+s ↔ (v-1)*s=(w-1)*t := by
  constructor <;> intro h <;> linear_combination h

end RailCapAndRebase
