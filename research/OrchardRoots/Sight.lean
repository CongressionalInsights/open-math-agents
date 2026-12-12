import MarkWindow

/-!
# Counting all events visible from a single reference
-/

namespace OrchardRoots.Flow
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Trio Ordered Marked)
open Zone (Good relative budget)
open Broad (seen Shallow)
open Freeze (touches)
open Belt (dist triangle)
open scoped symmDiff

variable {S A B Q X Y : Finset ℝ²} {T U V W : Finset Line}
  {x y z : Line → ℝ²} {p q a : ℝ²} {l j k : Line} {h : ℝ} {v : Line → ℝ}
  {m n d H L M K C R : ℕ} {E : ℝ² → Finset ℝ²} {s t : ℝ}

def sight (S : Finset ℝ²) (T : Finset Line) (h : ℝ)
    (v : Line → ℝ) (y : Line → ℝ²) (a : ℝ²) (d : ℕ) :=
  T.filter fun l => ∃ r, Belt.dist (code S h v y l) (seen h S a r) ≤ d

lemma shallow (o : Ordered S T h v) (mark : Marked S T y)
    (b : U ⊆ sight S T h v y a d) : Shallow S U h v a d := by
  intro l el p ep pl
  obtain ⟨i,r,e⟩ := mem_filter.mp (b el)
  refine ⟨r,?_⟩
  have g : (relative h 1 a).act S r = seen h S a r := by
    ext q
    simp only [Zone.Wires.act,mem_filter,seen,Zone.relative_value,one_mul,sub_pos]
  rw [Broad.same_sign,g,←change_mark o mark i ep pl]
  exact e

theorem sight_bound (C : ℕ) (cp : 0 < C) :
    ∃ M K : ℕ, 0 < M ∧
      ∀ {S Q : Finset ℝ²} {T : Finset Line} {d : ℕ}
        {v : Line → ℝ} {h : ℝ} {a : ℝ²} {y : Line → ℝ²}, M ≤ S.card → M ≤ d →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h → (∀ l ∈ T, l ∈ four S) →
        Ordered S T h v → Marked S T y → Q ⊆ S →
        C*((sight S T h v y a d).filter (touches Q)).card ≤ S.card*d + K*(Q.card+1)*d := by
  obtain ⟨M,K,mp,w⟩ := Broad.reference_zone C cp
  refine ⟨M,K,mp,?_⟩
  intro S Q T d v h a y ms md cap u sub o mark q
  let W := (sight S T h v y a d).filter (touches Q)
  have ws : W ⊆ sight S T h v y a d := filter_subset ..
  have wt : W ⊆ T := ws.trans (filter_subset ..)
  apply w ms md cap u (fun l e => sub l (wt e)) (fun l e => o _ (wt e))
    (shallow o mark ws) q
  intro l e
  obtain ⟨p,i,g⟩ := (mem_filter.mp e).2
  exact ⟨p,q i,g,i⟩

theorem sight_size :
    ∃ M L : ℕ, 0 < M ∧ 0 < L ∧
      ∀ {S : Finset ℝ²} {T : Finset Line} {d : ℕ}
        {v : Line → ℝ} {h : ℝ} {a : ℝ²} {y : Line → ℝ²}, M ≤ S.card → M ≤ d →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h → (∀ l ∈ T, l ∈ four S) →
        Ordered S T h v → Marked S T y →
        (sight S T h v y a d).card ≤ L*S.card*d := by
  obtain ⟨M,K,mp,w⟩ := sight_bound 1 one_pos
  refine ⟨M,1+K*2,mp,by omega,?_⟩
  intro S T d v h a y ms md cap u sub o mark
  have p := w (a := a) ms md cap u sub o mark Subset.rfl
  have all : (sight S T h v y a d).filter (touches S) = sight S T h v y a d :=
    filter_true_of_mem fun l i => ⟨y l,mark l (mem_filter.mp i).1⟩
  rw [all,one_mul] at p
  have le : S.card+1 ≤ 2*S.card := by omega
  exact p.trans ((Nat.add_le_add le_rfl
    (Nat.mul_le_mul_right d (Nat.mul_le_mul_left K le))).trans_eq (by ring))

end
end OrchardRoots.Flow

#print axioms OrchardRoots.Flow.shallow
#print axioms OrchardRoots.Flow.sight_bound
#print axioms OrchardRoots.Flow.sight_size
