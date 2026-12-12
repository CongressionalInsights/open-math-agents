import AtRest

/-!
# A nonzero conic test from two independent motions
-/

namespace OrchardRoots.Fixed
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {A : Finset P} {E U : Finset (P × P)} {k n C R H : ℕ}
  {x z a : P} {s : P → P → ℝ} {u v g h : P → P}
variable {ι : Type} {X : ι → P} {i j : ι}

def Q (u v : P → P) (X : ι → P) := quad X (u ∘ X) (v ∘ X)

lemma independent {x a b : P} (ab : wedge a b ≠ 0) (f : wedge x a = 0) (g : wedge x b = 0) :
    x = 0 := by
  apply Prod.ext <;> change _ = (0:ℝ) <;> apply mul_left_cancel₀ ab <;>
    simp only [wedge] at *
  · linear_combination a.1*g - b.1*f
  · linear_combination a.2*g - b.2*f

lemma Q_ne (a : wedge (u (X i)) (v (X i)) ≠ 0)
    (b : wedge (u (X j)) (v (X j)) ≠ 0) (ne : X i ≠ X j) : Q u v X i j ≠ 0 := by
  intro h
  have zero (d : P) : value (Q u v X i j) (X i + d) = 0 := by rw [h];simp [value]
  have test (d : P) :
      wedge (wedge d (u (X i)),wedge d (v (X i)))
        (wedge (X j-X i) (u (X j)),wedge (X j-X i) (v (X j))) = 0 := by
    have p := zero d
    have q := zero (-d)
    simp only [Q,quad_eval,ray,Function.comp_apply,wedge,Prod.fst_sub,Prod.snd_sub,
      Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] at p q ⊢
    linear_combination (q-p)/2
  have p := test (u (X i))
  have q := test (v (X i))
  rw [self_wedge] at p
  rw [self_wedge,wedge_swap (v (X i))] at q
  have f : wedge (X j-X i) (u (X j)) = 0 := by
    apply (mul_eq_zero.mp (show wedge (u (X i)) (v (X i))*wedge (X j-X i) (u (X j)) = 0 by
      simp only [wedge] at p ⊢;linear_combination -p)).resolve_left a
  have g : wedge (X j-X i) (v (X j)) = 0 := by
    apply (mul_eq_zero.mp (show wedge (u (X i)) (v (X i))*wedge (X j-X i) (v (X j)) = 0 by
      simp only [wedge] at q ⊢;linear_combination -q)).resolve_left a
  exact ne (sub_eq_zero.mp (independent b f g)).symm

lemma bracket (o : Two E s u v g h) (e : (X i,z) ∈ E) (d : (X j,z) ∈ E) :
    s (X i) z * s (X j) z * value (Q u v X i j) z =
      wedge (g z) (h z) * value (sec X i j) z := by
  let a := X i-z
  let b := X j-z
  obtain ⟨f1,f2⟩ := o _ _ e
  obtain ⟨g1,g2⟩ := o _ _ d
  unfold Hold at f1 f2 g1 g2
  rw [Q,quad_eval,sec,edge_value]
  change _ * _ * (wedge (wedge a (u (X i)), wedge a (v (X i)))
    (wedge b (u (X j)), wedge b (v (X j)))) = _ * wedge a b
  calc
    _ = (s (X i) z * wedge a (u (X i))) * (s (X j) z * wedge b (v (X j))) -
        (s (X i) z * wedge a (v (X i))) * (s (X j) z * wedge b (u (X j))) := by
      unfold wedge;ring
    _ = _ := by
      unfold a b
      rw [f1,f2,g1,g2]
      unfold wedge
      ring

end
end OrchardRoots.Fixed

#print axioms OrchardRoots.Fixed.Q_ne
#print axioms OrchardRoots.Fixed.bracket
