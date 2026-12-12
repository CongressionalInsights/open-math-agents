import ShortListsOfPairs

/-!
# Many nearby complete quadrangles of original four-point lines
-/

namespace OrchardRoots.Frame
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Zone (Good)
open History (Ordered Marked)
open OrchardRoots.Flow (code view partners)
open Belt (dist triangle)
open Track (supports)
open Shift (Tests)
open Recover (length)
open scoped EuclideanGeometry symmDiff

variable {S A B W : Finset ℝ²} {T U V G I : Finset Line} {l k j : Line}
    {h : ℝ} {v : Line → ℝ} {y : Line → ℝ²} {f : Line → Fin 4 → ℝ²}
    {E F : Finset (Line × Line)} {H K L J M C d r N m n : ℕ}
    {D : Tests (Fin (length M))}

/-- The exclusions concern pairs of opposite edges and adjacent edges respectively.
They can be chosen after seeing the full set of physical lines and the window width. -/
theorem rich_frames (C : ℕ) (cp : 0 < C) :
    ∃ H L Q : ℕ, 0 < H ∧ 0 < L ∧ 0 < Q ∧ ∀ J : ℕ, 0 < J →
      ∃ N M : ℕ, 0 < N ∧ ∃ D : Tests (Fin (length M)),
      ∀ {S : Finset ℝ²} {T : Finset Line} {d : ℕ}
        {h : ℝ} {v : Line → ℝ} {y : Line → ℝ²} {f : Line → Fin 4 → ℝ²}
        {E F : Finset (Line × Line)}, N ≤ d → H*d ≤ S.card →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h → Roles S T f →
        Ordered S T h v → Marked S T y →
        Q*E.card ≤ S.card^2*d^2 → Q*F.card ≤ S.card^2*d →
        C*(T.filter fun l => ¬ Ready S T f h v y d H L J M D E F l).card < S.card^2 := by
  obtain ⟨H,K,hp,kp,w⟩ := Spacing.angular_sample (2*C) (by positivity)
  obtain ⟨L,lp,k⟩ := window_squares (2*H) (by positivity)
  refine ⟨H,L,4*C*L,hp,lp,by positivity,?_⟩
  intro J jp
  obtain ⟨N,M,np,D,loc⟩ := w J jp
  refine ⟨N+K,M,by omega,D,?_⟩
  intro S T d h v y f E F size lo cap g roles o mark e b
  let U := T.filter fun l => ¬ Ready S T f h v y d H L J M D E F l
  have dp : 0 < d := by omega
  by_contra! bad
  obtain ⟨V,t,m,z,a⟩ := clean_part (show U ⊆ T from filter_subset ..) bad dp e b
  have vt : V ⊆ T := t.trans (filter_subset ..)
  have hs := loc (by omega : N ≤ d) lo (r := 1) one_pos (by omega)
    cap g (roles.restrict vt).physical (fun _ i => o _ (vt i)) (fun _ i => mark _ (vt i))
  obtain ⟨_,_,n⟩ : ∃ l ∈ V, Spacing.Sample S V h v y d 1 H J M D l := by
    by_contra! no
    rw [filter_true_of_mem no] at hs
    exact hs.not_ge m
  obtain ⟨G,W,w,scale,r⟩ := localize n
  have localT := w.more vt
  have sz : W.card ≤ 2*H*d := w.2.2.1.trans (by rw [mul_assoc];omega)
  obtain ⟨l,gl,many⟩ := k dp (roles.restrict localT.1).unique (locale_mass localT roles) sz scale
    (E := E) (F := F) (fun _ x => (z _ (w.1 x)).less localT.1)
      (fun _ x => (a _ (w.1 x)).less localT.1)
  exact (mem_filter.mp (t (w.1 gl))).2 ⟨G,W,localT,r,gl,many⟩

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.rich_frames
