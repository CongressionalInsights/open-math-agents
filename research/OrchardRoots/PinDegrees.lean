import PinMotions

/-!
# The number of coordinates that can move freely in a dense sample
-/

namespace OrchardRoots.Balance
open Finset Module
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep

variable {S B : Finset ℝ²} {T U : Finset Line} {m C d : ℕ} {L : Line}

def points (B : Finset ℝ²) (p : B) := chart p

variable (g : Pairs B U)

lemma Pairs.dot (r : Row B U) (u : B → Vector2) :
    (∑ p, dot2 (g.coeff p r) (u p)) =
    tangent (points B (anchor r)) (points B (g.q r)) (points B (g.s r))
      (u (anchor r)) (u (g.q r)) (u (g.s r)) := by
  have each (p : B) :
      dot2 (g.coeff p r) (u p) =
      (if p = anchor r then rate (points B (g.q r)) (points B (g.s r)) (u p) else 0) +
      (if p = g.q r then rate (points B (g.s r)) (points B (anchor r)) (u p) else 0) +
      (if p = g.s r then rate (points B (anchor r)) (points B (g.q r)) (u p) else 0) := by
    unfold Pairs.coeff
    split_ifs <;> simp [dot2,rate,points,normal] <;> ring
  simp only [each,sum_add_distrib,sum_ite_eq',mem_univ,if_true,tangent]

lemma Pairs.subspace (h : ∀ l ∈ U, l ∈ four B) {u : B → Vector2}
    (pres : preserves (points B) u) : u ∈ flex g.coeff := by
  intro r
  rw [g.dot]
  apply pres
  exact det_zero (h _ (row_mem r)) (incident r) (g.ql r) (g.sl r)
    (fun e => g.qs r (Subtype.ext e))

variable {J : Type} [Fintype J] {l : J → B} {c : J → Bool}

def Pairs.read (l : J → B) (c : J → Bool) : flex g.coeff →ₗ[ℝ] (J → ℝ) where
  toFun u := choice u.val l c
  map_add' x y := by
    funext i
    change choice (x.val+y.val) l c i = choice x.val l c i + choice y.val l c i
    cases z : c i <;> simp [choice,coord,z]
  map_smul' m x := by
    funext i
    change choice (m • x.val) l c i = m * choice x.val l c i
    cases z : c i <;> simp [choice,coord,z]

theorem free_bound (h : ∀ l ∈ U, l ∈ four B) (hd : 2 ≤ d)
    (deg : ∀ p ∈ B, d ≤ (U.filter fun l => p ∈ l).card)
    (free : Free (points B) l c) : d * Fintype.card J ≤ 48 * B.card := by
  obtain ⟨G⟩ := exists_pairs h
  have sur : Function.Surjective (G.read l c) := by
    intro v
    obtain ⟨u,p,e⟩ := free v
    exact ⟨⟨u,G.subspace h p⟩,e⟩
  have r := LinearMap.finrank_le_finrank_of_surjective sur
  rw [finrank_pi] at r
  exact (Nat.mul_le_mul_left _ r).trans (G.pin_dimension h hd deg)

theorem transcendence_bound {k : Type*} [Field k] [CharZero k] [Algebra k ℝ]
    (h : ∀ L ∈ U, L ∈ four B) (hd : 2 ≤ d)
    (deg : ∀ p ∈ B, d ≤ (U.filter fun L => p ∈ L).card)
    (ind : AlgebraicIndependent k (choice (points B) l c)) :
    d * Fintype.card J ≤ 48 * B.card :=
  free_bound h hd deg (independent_free ind)

theorem core_free_bound (core : Core S T C m L B U) (cm : 2*C ≤ m) (pos : 0 < m)
    (free : Free (points B) l c) : Fintype.card J ≤ 624 * C := by
  let d := m ⌈/⌉ C
  have cp : 0 < C := by
    by_contra! e
    have a := core.dense
    rw [Nat.eq_zero_of_le_zero e,zero_mul] at a
    exact (Nat.pow_pos pos).not_ge a
  have hd : 2 ≤ d := by
    have aux : m ≤ C*d := (ceilDiv_le_iff_le_mul cp).mp le_rfl
    exact Nat.le_of_mul_le_mul_left (by rw [mul_comm C 2]; exact cm.trans aux) cp
  have deg (p) (hp : p ∈ B) : d ≤ (U.filter fun l => p ∈ l).card :=
    (ceilDiv_le_iff_le_mul cp).mpr (core.busy p hp)
  have z := free_bound (fun L hl => (core.all L hl).1) hd deg free
  have aux : m ≤ C*d := (ceilDiv_le_iff_le_mul cp).mp le_rfl
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d by omega)
  refine z.trans ((Nat.mul_le_mul_left _ (core.size.trans (Nat.mul_le_mul_left _ aux))).trans ?_)
  exact le_of_eq (by ring)

end
end OrchardRoots.Balance

#print axioms OrchardRoots.Balance.transcendence_bound
#print axioms OrchardRoots.Balance.core_free_bound
