import CurveCuts

/-!
# A single derivative code on the first marks precludes positive line density
-/

namespace OrchardRoots.OneCurve
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Ordered Trio Marked)
open Cuts (level cuts cutsAt Expansion)

variable {S : Finset ℝ²} {T A : Finset Line} {h : ℝ}
  {x y z : Line → ℝ²} {v : Line → ℝ} {l j : Line} {p q : ℝ²}
  {m a d J H K r : ℕ} {g : ℝ → ℕ}

variable {F : Form}

lemma pattern_small (e : Expansion K (depth d) J a r) (jp : 0 < J)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (t : Trio S T y x z) (o : Ordered S T h v)
    (inj : Set.InjOn (key h) (↑S)) (nz : F ≠ 0) (lo : F.totalDegree ≤ d)
    (onF : ∀ l ∈ T, onCurve F (x l))
    (fixed : ∀ j ∈ T, ∀ k ∈ T, pattern F h d (x j) = pattern F h d (x k))
    (large : max (2*J) (a*(2*J+1)^r) ≤ S.card) : K*T.card < S.card^2 := by
  obtain ⟨small,big⟩ := max_le_iff.mp large
  let g := group S h (2*J)
  have mp : 0 < 2*J := by positivity
  refine e.small cap t o big (E := friends S h (2*J)) (fun p _ => friends_size inj mp p)
    (fun l => g (key h (x l))) ?_ (fun l _ j ej _ eq =>
      mem_filter.mpr ⟨(t.first _ ej).1,eq⟩)
    (fun l el => pattern_depth t o inj nz lo onF fixed (group_mono ..) el)
  convert! groups_few (fun l => key h (x l)) T h small using 1
  congr 3
  exact Subsingleton.elim ..

lemma choose_pattern (T : Finset Line) (x : Line → ℝ²) (F : Form) (h : ℝ) (d : ℕ) :
    ∃ A ⊆ T, T.card ≤ 3^(d+1)*A.card ∧
      ∀ j ∈ A, ∀ k ∈ A, pattern F h d (x j) = pattern F h d (x k) := by
  let I := (univ : Finset (Fin (d+1) → Fin 3))
  let f (j) := pattern F h d (x j)
  let B (r) := T.filter fun l => f l = r
  have maps : Set.MapsTo f (↑T) (↑I) := fun _ _ => mem_univ _
  obtain ⟨c,_,best⟩ := exists_max_image I (fun r => (B r).card) univ_nonempty
  refine ⟨B c,filter_subset ..,?_,fun _ ej _ ek =>
    (mem_filter.mp ej).2.trans (mem_filter.mp ek).2.symm⟩
  rw [card_eq_sum_card_fiberwise maps]
  refine (sum_le_sum best).trans_eq ?_
  rw [sum_const,smul_eq_mul]
  simp only [I,card_univ,Fintype.card_fun,Fintype.card_fin]

lemma restrict_trio (t : Trio S T y x z) (u : A ⊆ T) : Trio S A y x z :=
  ⟨fun _ e => t.sub _ (u e),fun _ e => t.pivot _ (u e),fun _ e => t.first _ (u e),
    fun _ e => t.last _ (u e),fun _ e => t.xy _ (u e),fun _ e => t.zy _ (u e),
    fun _ e => t.xz _ (u e)⟩

end
end OrchardRoots.OneCurve

#print axioms OrchardRoots.OneCurve.pattern_small
#print axioms OrchardRoots.OneCurve.choose_pattern
