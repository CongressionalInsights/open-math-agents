import Constants
import TangentWeb
import DegreeOne

/-!
# Passing a cubic certificate back to a finite sample
-/

namespace OrchardRoots.Web
open Motion Filter MvPolynomial
open scoped Classical
noncomputable section

def cubic {R : Type*} [CommRing R] (a b c d e f g h i j : R) : MvPolynomial (Fin 2) R :=
  C a + C b * X 0 + C c * X 1 + C d * X 0^2 + C e * (X 0*X 1) + C f * X 1^2 +
    C g * X 0^3 + C h * (X 0^2*X 1) + C i * (X 0*X 1^2) + C j * X 1^3

lemma deg3 {R : Type*} [CommRing R] (a b c d e f g h i j : R) :
    (cubic a b c d e f g h i j).totalDegree ≤ 3 := by
  have add {p q : MvPolynomial (Fin 2) R} (g : p.totalDegree ≤ 3) (h : q.totalDegree ≤ 3) :
      (p + q).totalDegree ≤ 3 := (totalDegree_add ..).trans (max_le g h)
  have mul (c : R) {p : MvPolynomial (Fin 2) R} (h : p.totalDegree ≤ 3) :
      (C c * p).totalDegree ≤ 3 := (totalDegree_mul ..).trans (by simpa using h)
  have x (i : Fin 2) (a : ℕ) : (X i ^ a : MvPolynomial (Fin 2) R).totalDegree ≤ a := by
    cases subsingleton_or_nontrivial R with
    | inl h => rw [Subsingleton.elim ((X i)^a : MvPolynomial (Fin 2) R) 0]; simp
    | inr h => simp
  have y (a b : ℕ) (hab : a+b ≤ 3) :
      ((X 0)^a*(X 1)^b : MvPolynomial (Fin 2) R).totalDegree ≤ 3 :=
    (totalDegree_mul ..).trans ((Nat.add_le_add (x _ _) (x _ _)).trans hab)
  exact add (add (add (add (add (add (add (add (add (by simp) (mul b (by
    simpa only [pow_one] using (x 0 1).trans (show 1 ≤ 3 by decide)))) (mul c (by
    simpa only [pow_one] using (x 1 1).trans (show 1 ≤ 3 by decide))))
    (mul d ((x 0 2).trans (by decide)))) (mul e (by simpa only [pow_one] using y 1 1 (by decide))))
    (mul f ((x 1 2).trans (by decide)))) (mul g (x 0 3)))
    (mul h (by simpa only [pow_one] using y 2 1 (by decide))))
    (mul i (by simpa only [pow_one] using y 1 2 (by decide)))) (mul j (x 1 3))

lemma val_cubic (a b c d e f g h i j x y : ℝ) :
    value (cubic a b c d e f g h i j) (x,y) =
      a + b*x + c*y + d*x^2 + e*x*y + f*y^2 + g*x^3 + h*x^2*y + i*x*y^2 + j*y^3 := by
  simp [value,cubic,atPt,mul_assoc]

lemma cubic_ne {a b c d e f g h i j : ℝ} (n : g ≠ 0 ∨ h ≠ 0 ∨ i ≠ 0 ∨ j ≠ 0) :
    cubic a b c d e f g h i j ≠ 0 := by
  intro z
  have ev (x y : ℝ) := (val_cubic a b c d e f g h i j x y).symm
  simp only [z,value,map_zero] at ev
  have v (t : ℝ) : g + h*t + i*t^2 + j*t^3 = 0 := by
    linear_combination (ev 3 (3*t) - 3 * ev 2 (2*t) + 3 * ev 1 t - ev 0 0)/6
  have e := v 0
  have o := v 1
  have u := v (-1)
  have w := v 2
  rcases n with n|n|n|n <;> apply n <;> linarith

lemma pass_cubic {x y : Tests → ℝ} (h : CubicAt Base (sample x) (sample y)) :
    ∃ F : Family, F.totalDegree ≤ 3 ∧
      ∀ᶠ s in along, spec F (cost s) ≠ 0 ∧ value (spec F (cost s)) (x s,y s) = 0 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,fa,fb,fc,fd,fe,ff,fg,fh,fi,fj,nz,eq⟩ := h
  obtain ⟨a,rfl⟩ := fixed_down fa
  obtain ⟨b,rfl⟩ := fixed_down fb
  obtain ⟨c,rfl⟩ := fixed_down fc
  obtain ⟨d,rfl⟩ := fixed_down fd
  obtain ⟨e,rfl⟩ := fixed_down fe
  obtain ⟨f,rfl⟩ := fixed_down ff
  obtain ⟨g,rfl⟩ := fixed_down fg
  obtain ⟨h,rfl⟩ := fixed_down fh
  obtain ⟨i,rfl⟩ := fixed_down fi
  obtain ⟨j,rfl⟩ := fixed_down fj
  refine ⟨cubic a b c d e f g h i j,deg3 ..,?_⟩
  have ev : ∀ᶠ s in along,
      a (cost s) + b (cost s)*x s + c (cost s)*y s + d (cost s)*x s^2 +
      e (cost s)*x s*y s + f (cost s)*y s^2 + g (cost s)*x s^3 +
      h (cost s)*x s^2*y s + i (cost s)*x s*y s^2 + j (cost s)*y s^3 = 0 :=
    (Germ.coe_eq (g := fun _ => 0)).mp eq
  have nt (f : ℕ → ℝ) (h : sample (f ∘ cost) ≠ 0) :
      ∀ᶠ s in along, f (cost s) ≠ 0 := by
    apply (Ultrafilter.eventually_not (f := observer)).mpr
    intro e
    apply h
    exact (Germ.coe_eq (g := fun _ => 0)).mpr e
  have n : ∀ᶠ s in along, g (cost s) ≠ 0 ∨ h (cost s) ≠ 0 ∨ i (cost s) ≠ 0 ∨ j (cost s) ≠ 0 := by
    rcases nz with n|n|n|n
    · exact (nt _ n).mono fun _ hs => .inl hs
    · exact (nt _ n).mono fun _ hs => .inr (.inl hs)
    · exact (nt _ n).mono fun _ hs => .inr (.inr (.inl hs))
    exact (nt _ n).mono fun _ hs => .inr (.inr (.inr hs))
  filter_upwards [n,ev] with s ns es
  have hs : spec (cubic a b c d e f g h i j) (cost s) =
      cubic (a (cost s)) (b (cost s)) (c (cost s)) (d (cost s)) (e (cost s))
        (f (cost s)) (g (cost s)) (h (cost s)) (i (cost s)) (j (cost s)) := by
    simp [spec,cubic]
  rw [hs,val_cubic]
  exact ⟨cubic_ne ns, es⟩

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.pass_cubic
