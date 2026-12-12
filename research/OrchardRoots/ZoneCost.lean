import AngularPrediction

/-!
# Counting arbitrary subsets under a bound on their occupancy in each core
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep

variable {S : Finset ℝ²} {T U D : Finset Line} {p : ℝ²} {L M : Line} {h : ℝ}
variable {v : Line → ℝ} {m k r R C B : ℕ}
variable {y x z : Line → ℝ²} {E : Finset (ℝ² × ℝ²)}

variable (sub : ∀ l ∈ T, l ∈ four S)
  (g : Partition S T v m y) (k R : ℕ)

def Occupancy (S : Finset ℝ²) (T D : Finset Line) (v : Line → ℝ) (m : ℕ)
    (y : Line → ℝ²) (g : Partition S T v m y) (R k : ℕ) : Prop :=
  ∀ {V U : Finset Line} {a : Finset ℝ²} {L : Line}, Core S T R m L a U → V ⊆ U →
    V ⊆ D → (∀ l ∈ V, ∀ q ∈ V, g.key l = g.key q) → V.card ≤ k

include sub in
lemma occupancy_in_cell (b : Box) (ss : D ⊆ T)
    (inBox : ∀ l ∈ D, zone (g.key l) = b) (lim : Occupancy S T D v m y g R k) :
    R * D.card ≤ R*k*((T.image g.key).filter fun j => zone j = b).card + 14*m^2 := by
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
    have count : U.card ≤ k * J.card := by
      rw [card_eq_sum_card_fiberwise into]
      refine (sum_le_sum (g := fun _ => k) (fun j _ => ?_)).trans
        (by rw [sum_const,smul_eq_mul,mul_comm])
      exact lim core (filter_subset ..) ((filter_subset ..).trans s)
        (fun _ h _ j => (mem_filter.mp h).2.trans (mem_filter.mp j).2.symm)
    have v := Nat.mul_le_mul_left R count
    rw [←mul_assoc] at v
    change R*D.card ≤ R*k*J.card + _
    omega
  omega

include sub in
theorem occupancy_bound (ss : D ⊆ T) (lim : Occupancy S T D v m y g R k) :
    R*m*D.card ≤ (R*k*74+70*m)*S.card^2 := by
  let K := T.image g.key
  let B := K.image zone
  let f : Line → Box := zone ∘ g.key
  have maps : Set.MapsTo f (↑D) (↑B) :=
    fun l a => mem_image_of_mem _ (mem_image_of_mem _ (ss a))
  have all : Set.MapsTo zone (↑K) (↑B) := fun _ h => mem_image_of_mem _ h
  have one (b) (_ : b ∈ B) : R*(D.filter fun l => f l = b).card ≤
      R*k*(K.filter fun j => zone j = b).card + 14*m^2 :=
    occupancy_in_cell sub g k R b ((filter_subset ..).trans ss)
      (fun _ h => (mem_filter.mp h).2) (fun core e p =>
        lim core e (p.trans (filter_subset ..)))
  have h := sum_le_sum one
  rw [←mul_sum,←card_eq_sum_card_fiberwise maps,sum_add_distrib,←mul_sum,
    ←card_eq_sum_card_fiberwise all,sum_const,smul_eq_mul] at h
  have first : K.card*m ≤ 74*S.card^2 := g.locations
  have last : B.card*m^2 ≤ 5*S.card^2 := g.count
  calc
    _ = R*D.card*m := by ring
    _ ≤ _ := Nat.mul_le_mul_right m h
    _ = R*k*(K.card*m) + 14*m*(B.card*m^2) := by ring
    _ ≤ R*k*(74*S.card^2) + 14*m*(5*S.card^2) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ first) (Nat.mul_le_mul_left _ last)
    _ = _ := by ring


end
end OrchardRoots.History

#print axioms OrchardRoots.History.occupancy_bound
