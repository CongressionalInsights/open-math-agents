import ThreeRoots

/-!
# Descending the three incidences together
-/

namespace OrchardRoots.Local
open Motion Web Finset MvPolynomial Filter
open scoped Classical
noncomputable section

lemma pass_all {x y u v p q : Tests → ℝ}
    (h : Simul Base (sample x) (sample y) (sample u) (sample v) (sample p) (sample q)) :
    ∃ F : Family, F.totalDegree ≤ 3 ∧
      ∀ᶠ s in along, spec F (cost s) ≠ 0 ∧ value (spec F (cost s)) (x s,y s) = 0 ∧
        value (spec F (cost s)) (u s,v s) = 0 ∧ value (spec F (cost s)) (p s,q s) = 0 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,fa,fb,fc,fd,fe,ff,fg,fh,fi,fj,nz,e₁,e₂,e₃⟩ := h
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
  have van {x y : Tests → ℝ}
      (z : formula (sample (a ∘ cost)) (sample (b ∘ cost)) (sample (c ∘ cost))
        (sample (d ∘ cost)) (sample (e ∘ cost)) (sample (f ∘ cost)) (sample (g ∘ cost))
        (sample (h ∘ cost)) (sample (i ∘ cost)) (sample (j ∘ cost)) (sample x) (sample y) = 0) : ∀ᶠ s in along,
      a (cost s) + b (cost s)*x s + c (cost s)*y s + d (cost s)*x s^2 +
      e (cost s)*x s*y s + f (cost s)*y s^2 + g (cost s)*x s^3 +
      h (cost s)*x s^2*y s + i (cost s)*x s*y s^2 + j (cost s)*y s^3 = 0 :=
    (Germ.coe_eq (g := fun _ => 0)).mp z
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
  filter_upwards [n,van e₁,van e₂,van e₃] with s ns h₁ h₂ h₃
  have hs : spec (cubic a b c d e f g h i j) (cost s) =
      cubic (a (cost s)) (b (cost s)) (c (cost s)) (d (cost s)) (e (cost s))
        (f (cost s)) (g (cost s)) (h (cost s)) (i (cost s)) (j (cost s)) := by
    simp [spec,cubic]
  rw [hs,val_cubic,val_cubic,val_cubic]
  exact ⟨cubic_ne ns,h₁,h₂,h₃⟩

end
end OrchardRoots.Local

#print axioms OrchardRoots.Local.pass_all
