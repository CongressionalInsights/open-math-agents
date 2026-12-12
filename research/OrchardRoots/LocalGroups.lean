import ThinBatches

/-!
# Every late target in a dense subfamily, up to a specified error
-/

namespace OrchardRoots.Grouping
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Partition Trio Marked Key zone past)

variable {S B W : Finset ℝ²} {T U V A : Finset Line} {C m R K : ℕ}
  {x y z : Line → ℝ²} {v : Line → ℝ} {h : ℝ} {l k : Line}

open Recover (Works length)
open Freeze (From contains degree touches)
open Shift (Tests)
open History (Ordered)
variable {r s b : ℕ} {D : Tests (Fin r)}

open History (position position_mono position_inj position_lt)
open Gap (menu step cost inputs Earlier)
open Zone (Good Escape width budget Outside Trapped)
open Gap (index)
variable {d M i g f : ℕ} {F : Tests (Fin i)} {a p q : ℝ²} {ρ t t' : ℝ}
    {E : ℝ² → Finset ℝ²} {Y : Finset ℝ²}

variable {j t₀ n H : ℕ} {N : Finset Line}


/-- Fix the number n of earlier lines and a minimum spacing j ≥ 1.
The angular diameter d and the reuse cap K are independent of sample size.
An arbitrary small relation on first marks can also be forbidden. -/
theorem local_groups (C n j : ℕ) (cp : 0 < C) (jp : 0 < j) :
    ∃ d H K : ℕ, 0 < d ∧ 0 < H ∧ 0 < K ∧
      ∀ {S : Finset ℝ²} {T : Finset Line} {x y z : Line → ℝ²} {h : ℝ}
        {v : Line → ℝ} {E : ℝ² → Finset ℝ²}, H ≤ S.card →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h → Trio S T y x z → Ordered S T h v →
        (∀ q ∈ S, E q ⊆ S) → H*Zone.budget E S ≤ S.card^2 →
        ∀ A ⊆ T,
          C*(A.filter fun l => ¬Participates T A v y x E (n+1) j d K l).card < S.card^2 := by
  obtain ⟨d,H,dp,hp,w⟩ := force n j jp C cp
  refine ⟨d,2*H,2*d*(2*H),dp,by positivity,by positivity,?_⟩
  intro S T x y z h v E large cap g tr o e m A a
  exact participate w dp (by omega) cap g tr o e m a

lemma Batch.distinct (tr : Trio S T y x z) (o : Ordered S T h v)
    (a : U ⊆ T) (e : Batch T v y x E j d U) (l) (el : l ∈ U) (k) (ek : k ∈ U)
    (ne : l ≠ k) :
    y l = y k ∧ x l ≠ x k ∧
      (index T v y k + j ≤ index T v y l ∨ index T v y l + j ≤ index T v y k) := by
  have w := (e.1 _ el _ ek).1
  have di : x l ≠ x k := by
    intro h
    have t := tr.separate (a el) (a ek) w ne
    rw [w,h] at t
    apply t
    unfold Motion.wedge
    ring
  have q : index T v y l ≠ index T v y k :=
    fun c => ne (unique tr o a _ el _ ek w c)
  exact ⟨w,di,(lt_or_gt_of_ne q).symm.imp
    (fun g => (e.2 _ el _ ek g).1) (fun g => (e.2 _ ek _ el g).1)⟩

end
end OrchardRoots.Grouping

#print axioms OrchardRoots.Grouping.local_groups
#print axioms OrchardRoots.Grouping.Batch.distinct
