import PinFrame

/-!
# Differentiating a collinearity constraint over any field of characteristic zero
-/

namespace OrchardRoots.Balance
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} {K : Type*} [Field K]

def triple (p q s : K × K) :=
  (q.1-p.1)*(s.2-p.2) - (q.2-p.2)*(s.1-p.1)

def rate (q s u : K × K) := (q.2-s.2)*u.1 + (s.1-q.1)*u.2

def tangent (p q s a b c : K × K) := rate q s a + rate s p b + rate p q c

def velocity (f : K →+* Motion.Dual K) (x : K × K) := ((f x.1).snd,(f x.2).snd)

lemma tangent_zero {p q s : K × K} (e : triple p q s = 0) (f : K →+* Motion.Dual K)
    (fixF : ∀ v, (f v).fst = v) :
    tangent p q s (velocity f p) (velocity f q) (velocity f s) = 0 := by
  have h := congrArg (fun a => (f a).snd) e
  simp only [triple,map_sub,map_zero,map_mul] at h
  change ((f q.1).fst-(f p.1).fst)*((f s.2).snd-(f p.2).snd) +
    ((f q.1).snd-(f p.1).snd)*((f s.2).fst-(f p.2).fst) -
    (((f q.2).fst-(f p.2).fst)*((f s.1).snd-(f p.1).snd) +
    ((f q.2).snd-(f p.2).snd)*((f s.1).fst-(f p.1).fst)) = 0 at h
  simp only [fixF] at h
  unfold tangent rate velocity
  dsimp only
  linear_combination h

def choice (x : I → Vector2) (l : J → I) (c : J → Bool) (j : J) :=
  coord (x (l j)) (c j)

def preserves (x u : I → Vector2) :=
  ∀ p q s, triple (x p) (x q) (x s) = 0 → tangent (x p) (x q) (x s) (u p) (u q) (u s) = 0

def Free (x : I → Vector2) (l : J → I) (c : J → Bool) :=
  ∀ v : J → ℝ, ∃ u : I → Vector2, preserves x u ∧ choice u l c = v

theorem independent_free {k : Type*} [Field k] [CharZero k] [Algebra k ℝ]
    {x : I → Vector2} {l : J → I} {c : J → Bool}
    (ind : AlgebraicIndependent k (choice x l c)) : Free x l c := by
  intro v
  obtain ⟨f,hf,_,values⟩ := Motion.free_motion ind v
  refine ⟨velocity f ∘ x,fun _ _ _ e => tangent_zero e f hf,?_⟩
  funext i
  have h := values i
  cases z : c i <;> simp [choice,coord,z,velocity] at h ⊢ <;> exact h

lemma Free.restrict {Y : Type} {x : I → Vector2} {l : J → I} {c : J → Bool}
    (h : Free x l c) (b : Y → I) (a : J → Y) (e : ∀ j, b (a j) = l j) :
    Free (x ∘ b) a c := by
  intro v
  obtain ⟨u,hu,rfl⟩ := h v
  exact ⟨u ∘ b,fun p q s => hu (b p) (b q) (b s),
    funext (fun j => by simp only [choice,Function.comp_apply,e])⟩

end
end OrchardRoots.Balance

#print axioms OrchardRoots.Balance.independent_free
