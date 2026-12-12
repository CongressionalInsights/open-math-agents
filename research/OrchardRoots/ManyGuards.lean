import PointWitness

/-!
# Every distant observation changes many strict inequalities
-/

namespace OrchardRoots.Glass
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Zone (Good Wires relative relative_value)
open Broad (seen along along_paint)
open Belt (dist triangle paint spot)
open OrchardRoots.Flow (visible)
open Spacing (join time tie)
open scoped symmDiff

variable {S A B X Y W : Finset ℝ²} {p q a c : ℝ²}
  {h b s t u v w z r : ℝ} {d n m H L R J M K C N : ℕ}
  {P Q : Finset (ℝ² × ℝ²)} {I : Finset ℝ}

lemma distance (X Y : Finset ℝ²) : dist X Y = (X ∆ Y).card := by
  unfold Belt.dist
  rw [show (fun a b : ℝ² => Classical.propDecidable (a = b)) =
    (inferInstance : DecidableEq ℝ²) from Subsingleton.elim ..]

def crowd (S : Finset ℝ²) (h : ℝ) (p : ℝ²) (s : ℝ) :=
  S.filter fun a => val h s (chart a) = val h s (chart p)

lemma crowd_le (cap : NonCollinearFor 5 (S : Set ℝ²)) (h : ℝ) (p : ℝ²) (s : ℝ) :
    (crowd S h p s).card ≤ 4 := Flow.ray_cap cap h s (val h s (chart p))

def guards (S : Finset ℝ²) (h : ℝ) (p q : ℝ²) (s t : ℝ) :=
  S.filter fun a => bars h p q s t a

def errors (S X : Finset ℝ²) (h : ℝ) (p : ℝ²) (s : ℝ) :=
  (X ∆ seen h S p s) ∪ crowd S h p s

lemma errors_size (cap : NonCollinearFor 5 (S : Set ℝ²)) (k : dist X (seen h S p s) ≤ d) :
    (errors S X h p s).card ≤ d+4 := (card_union_le ..).trans
      (Nat.add_le_add ((distance ..).ge.trans k) (crowd_le cap h p s))

lemma guards_cover (e : Observation S h d H R p q X s t) :
    X ∆ join S h p q ⊆ guards S h p q s t ∪
      (crowd S h p (time h p q) ∪ (errors S X h p s ∪ errors S X h q t)) := by
  intro a i
  have ea : a ∈ S := (mem_symmDiff.mp i).elim
    (fun v => e.sub v.1) (fun v => (mem_filter.mp v.1).1)
  change a ∈ X ∆ seen h S p (time h p q) at i
  simp only [guards,errors,crowd,mem_union,mem_symmDiff,seen,mem_filter,ea,true_and,
    bars,faces,splitAt,relative_value,one_mul,sub_neg,sub_pos] at i ⊢
  have u := lt_trichotomy (val h (time h p q) (chart a)) (val h (time h p q) (chart p))
  have v := lt_trichotomy (val h s (chart a)) (val h s (chart p))
  have w := lt_trichotomy (val h t (chart a)) (val h t (chart q))
  rcases i with ⟨i,j⟩|⟨i,j⟩
  · rcases u with l|l|l
    · rcases v with a|a|a
      · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl ⟨i,a.not_gt⟩))))
      · exact Or.inr (Or.inr (Or.inl (Or.inr a)))
      rcases w with b|b|b
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨i,b.not_gt⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr b)))
      exact Or.inl ⟨Or.inr ⟨l,a⟩, Or.inr ⟨l,b⟩⟩
    · exact Or.inr (Or.inl l)
    exact (j l).elim
  rcases v with a|a|a
  · rcases w with b|b|b
    · exact Or.inl ⟨Or.inl ⟨i,a⟩, Or.inl ⟨i,b⟩⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr b)))
    exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨b,j⟩))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr a)))
  exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr ⟨a,j⟩))))

lemma guards_size (e : Observation S h d H R p q X s t)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (dp : 0 < d) (big : 224*d ≤ R) :
    R ≤ 16*(guards S h p q s t).card := by
  have n : dist X (join S h p q) ≤ (guards S h p q s t).card + (4+(d+4+(d+4))) :=
    (le_of_eq (distance ..)).trans <| (card_le_card (guards_cover e)).trans ((card_union_le ..).trans
      (Nat.add_le_add le_rfl ((card_union_le ..).trans (Nat.add_le_add
        (crowd_le cap _ _ _) ((card_union_le ..).trans
          (Nat.add_le_add (errors_size cap e.nearLeft) (errors_size cap e.nearRight)))))))
  have b := e.low
  omega

lemma obs_size (e : Observation S h d H R p q X s t) : R ≤ 8*S.card := by
  refine e.low.trans (Nat.mul_le_mul_left _ ((distance ..).le.trans (card_le_card ?_)))
  intro a i
  exact (mem_symmDiff.mp i).elim (fun j => e.sub j.1) (fun j => (mem_filter.mp j.1).1)

end
end OrchardRoots.Glass

#print axioms OrchardRoots.Glass.crowd_le
#print axioms OrchardRoots.Glass.errors_size
#print axioms OrchardRoots.Glass.guards_cover
#print axioms OrchardRoots.Glass.guards_size
#print axioms OrchardRoots.Glass.obs_size
