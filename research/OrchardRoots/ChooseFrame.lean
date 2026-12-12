import ClearRows

/-!
# A frame of distinct endpoints with no frequent proportional pair
-/

namespace OrchardRoots.Fixed
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {A : Finset P} {E U : Finset (P × P)} {k n C R H : ℕ}
  {x z a : P} {s : P → P → ℝ} {u v g h : P → P}
def Frame (A : Finset P) (E : Finset (P × P)) (s : P → P → ℝ)
    (n R : ℕ) (B : Finset P) :=
  ∀ x ∈ B, ∀ a ∈ B, x ≠ a → ¬follows A E s n R x a

lemma Frame.more {B : Finset P} (f : Frame A E s n R B) (hx : x ∈ A)
    (h : x ∉ skip A E s n R B) : Frame A E s n R (insert x B) := by
  have g (a) (ha : a ∈ B) : ¬follows A E s n R x a := fun t =>
    h (mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hx,t⟩⟩))
  intro y hy a ha ne
  rcases mem_insert.mp hy with rfl|yB
  · rcases mem_insert.mp ha with rfl|aB
    · exact (ne rfl).elim
    exact g _ aB
  rcases mem_insert.mp ha with rfl|aB
  · exact fun t => g _ yB t.flip
  exact f _ yB _ aB ne

theorem choose_frame (m C : ℕ) (cp : 0 < C) :
    ∃ K H : ℕ, 0 < K ∧ 0 < H ∧
      ∀ {A : Finset P} {E : Finset (P × P)} {s : P → P → ℝ} {n R : ℕ},
      H ≤ n → A.card ≤ n → Chords A E s → n^2 ≤ C*E.card →
      Uncrowded A E s n R H →
      ∃ B ⊆ A, B.card = m ∧ Frame A E s n R B ∧
        ∃ U ⊆ E, n^2 ≤ K*U.card ∧ ∀ x ∈ B, ∀ e ∈ U, (x,e.2) ∈ E := by
  induction m with
  | zero =>
    refine ⟨C,1,cp,one_pos,?_⟩
    intro A E s n R _ _ _ mass _
    exact ⟨∅,empty_subset _,card_empty,by simp [Frame],E,Subset.rfl,mass,by simp⟩
  | succ m ih =>
    obtain ⟨K,H,kp,hp,sel⟩ := ih
    refine ⟨(2*K)^2,max H (4*K*(m+1)),by positivity,lt_max_of_lt_left hp,?_⟩
    intro A E s n R big an d mass p
    have prev : Uncrowded A E s n R H := fun a =>
      (Nat.mul_le_mul_right _ (le_max_left _ _)).trans_lt (p a)
    obtain ⟨B,bs,bm,f,U,us,q,c⟩ := sel ((le_max_left _ _).trans big) an d mass prev
    obtain ⟨x,hx,t,V,vs,w,l⟩ := choose_row p d an us q bm big
      (le_max_right ..) (lt_max_of_lt_left hp)
    have nb : x ∉ B := fun y => t (mem_union_left _ y)
    refine ⟨insert x B,insert_subset hx bs,by rw [card_insert_of_notMem nb,bm],
      f.more hx t,V,vs.trans us,w,?_⟩
    intro y hy e he
    rcases mem_insert.mp hy with rfl|h
    · exact l _ he
    exact c y h e (vs he)

end
end OrchardRoots.Fixed

#print axioms OrchardRoots.Fixed.choose_frame
