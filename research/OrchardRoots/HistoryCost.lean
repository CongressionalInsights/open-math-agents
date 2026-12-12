import Previous

/-!
# Counting all failures by the actual lines, one part at a time
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep

variable {S : Finset ℝ²} {T U : Finset Line} {p : ℝ²} {L M : Line} {h : ℝ}
variable {v : Line → ℝ} {m k r R C : ℕ}

variable {pivot : Line → ℝ²}

open MvPolynomial

variable {F : Model r} {w : Fin r → ℚ} {x : ℝ² → Line → ℝ}

variable (u : Universal R m F) (nz : aeval (fun i => (w i : ℝ)) F ≠ 0)
  (o : Ordered S T h v) (sub : ∀ l ∈ T, l ∈ four S) (obs : Reading S T x)
  (g : Partition S T v m pivot) (a : Marked S T pivot)

include u nz o sub obs a in
lemma failures_in_cell (b : Box) {D : Finset Line} (ss : D ⊆ T)
    (inBox : ∀ l ∈ D, zone (g.key l) = b)
    (bad : ∀ l ∈ D, x (pivot l) l ∉ forecasts T v m x F w (pivot l) l) :
    R * D.card ≤ R*r*((T.image g.key).filter fun j => zone j = b).card + 14*m^2 := by
  have onB (l) (q : l ∈ D) : marks S l ⊆ g.cells b := (inBox _ q) ▸ g.holds _ (ss q)
  obtain ⟨U,s,thick,low⟩ := trim (marks S) onB R m
  have size : m*(g.cells b).card ≤ 13*m^2 :=
    (Nat.mul_le_mul_left _ (g.size b)).trans_eq (by ring)
  by_cases c : m^2 ≤ R*U.card
  · rcases U.eq_empty_or_nonempty with e|⟨l,hl⟩
    · rw [e,card_empty,mul_zero] at low
      omega
    have hsub : ∀ L ∈ U, L ∈ four S := fun L hL => sub L (ss (s hL))
    let B := S.filter fun p => ∃ L ∈ U, p ∈ L
    have core : Core S T R m l B U := by
      have take (L) (a : L ∈ U) (p) (h : p ∈ S) (e : p ∈ L) : p ∈ B :=
        mem_filter.mpr ⟨h,L,a,e⟩
      refine ⟨s.trans ss,hl,c,filter_subset ..,?_,fun L a =>
        ⟨mem_after_restriction (filter_subset ..) (hsub L a) (take L a),take L a⟩,?_⟩
      · rw [←card_image_of_injective _ chart.injective]
        refine (card_le_card (t := g.cells b) ?_).trans (g.size b)
        intro q hq
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
        obtain ⟨w,L,u,e⟩ := mem_filter.mp hp
        exact onB _ (s u) ((mark_mem w).mpr e)
      intro p hp
      obtain ⟨w,L,u,e⟩ := mem_filter.mp hp
      have h := thick L u (chart p) ((mark_mem w).mpr e)
      unfold degree at h
      simp only [mark_mem w] at h
      exact h
    let J := (T.image g.key).filter fun j => zone j = b
    have into : Set.MapsTo g.key (↑U) (↑J) :=
      fun L a => mem_filter.mpr ⟨mem_image_of_mem _ (ss (s a)),inBox L (s a)⟩
    have count : U.card ≤ r * J.card := by
      rw [card_eq_sum_card_fiberwise into]
      refine (sum_le_sum (g := fun _ => r) (fun j _ => ?_)).trans
        (by rw [sum_const,smul_eq_mul,mul_comm])
      refine few_misses u nz o sub obs g a core (filter_subset ..) ?_ ?_
      · exact fun _ h _ k => (mem_filter.mp h).2.trans (mem_filter.mp k).2.symm
      exact fun _ h => bad _ (s (mem_filter.mp h).1)
    have v := Nat.mul_le_mul_left R count
    rw [←mul_assoc] at v
    change R*D.card ≤ R*r*J.card + _
    omega
  omega

end
end OrchardRoots.History

#print axioms OrchardRoots.History.failures_in_cell
