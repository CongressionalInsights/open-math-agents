import PairBudget

/-!
# Simultaneously avoiding sparse prescribed pairs and repeated pairs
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


def Light (T : Finset Line) (v : Line → ℝ) (y x : Line → ℝ²)
    (d K : ℕ) (U : Finset Line) :=
  ∀ p ∈ U, ∀ q ∈ U, p ≠ q → (uses T v y x d (x p) (x q)).card < K

def combined (S : Finset ℝ²) (T : Finset Line) (v : Line → ℝ) (y x : Line → ℝ²)
    (d K : ℕ) (E : ℝ² → Finset ℝ²) (p : ℝ²) := E p ∪ frequent S T v y x d K p

lemma charge_combined (tr : Trio S T y x z) (o : Ordered S T h v)
    (dp : 0 < d) (m : 2*H*Zone.budget E S ≤ S.card^2) :
    H*Zone.budget (combined S T v y x d (2*d*(2*H)) E) S ≤ S.card^2 := by
  let K := 2*d*(2*H)
  let F := frequent S T v y x d K
  have cost : Zone.budget (combined S T v y x d K E) S ≤
      Zone.budget E S + Zone.budget F S := by
    unfold Zone.budget
    rw [← sum_add_distrib]
    exact sum_le_sum fun _ _ => card_union_le ..
  have f := frequent_budget tr o d K
  have l : 2*H*Zone.budget F S ≤ S.card^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*d by positivity)
    rw [←mul_assoc,mul_comm (2*d) (S.card^2)]
    exact f
  have j := Nat.mul_le_mul_left H cost
  rw [mul_add] at j
  rw [mul_assoc] at m l
  change H*Zone.budget (combined S T v y x d K E) S ≤ _
  omega

lemma extract_batch (tr : Trio S T y x z) (o : Ordered S T h v)
    (a : U ⊆ T) (e : Batch T v y x (combined S T v y x d K E) j d U) :
    Batch T v y x E j d U ∧ Light T v y x d K U := by
  have one (l) (el : l ∈ U) (k) (ek : k ∈ U) (lq : index T v y k < index T v y l) :
      (uses T v y x d (x l) (x k)).card < K := by
    have h := (e.2 _ el _ ek lq).2
    exact lt_of_not_ge fun r => h (mem_union_right _ (mem_filter.mpr
      ⟨(tr.first _ (a ek)).1,r⟩))
  refine ⟨⟨e.1,?_⟩,?_⟩
  · intro p i q h l
    obtain ⟨n,w⟩ := e.2 p i q h l
    exact ⟨n,fun r => w (mem_union_left _ r)⟩
  intro p i q h ne
  have v' : index T v y q ≠ index T v y p :=
    fun r => ne (unique tr o a _ i _ h (e.1 _ i _ h).1 r.symm)
  rcases lt_or_gt_of_ne v' with b|b
  · exact one _ i _ h b
  exact (uses_flip ..).trans_lt (one _ h _ i b)

def Participates (T A : Finset Line) (v : Line → ℝ) (y x : Line → ℝ²)
    (E : ℝ² → Finset ℝ²) (n j d K : ℕ) (l : Line) :=
  ∃ U ⊆ A, l ∈ U ∧ U.card = n ∧ Batch T v y x E j d U ∧
    Light T v y x d K U ∧ ∀ k ∈ U, index T v y k ≤ index T v y l

theorem participate (w : Forces C (n+1) j d H) (dp : 0 < d)
    (sz : H ≤ S.card) (cap : NonCollinearFor 5 (S : Set ℝ²)) (g : Good S h)
    (tr : Trio S T y x z) (o : Ordered S T h v)
    (e : ∀ q ∈ S, E q ⊆ S) (m : 2*H*Zone.budget E S ≤ S.card^2) (a : A ⊆ T) :
    C*(A.filter fun l => ¬Participates T A v y x E (n+1) j d (2*d*(2*H)) l).card <
      S.card^2 := by
  by_contra! mass
  have s (q) (h : q ∈ S) : combined S T v y x d (2*d*(2*H)) E q ⊆ S :=
    union_subset (e q h) (filter_subset ..)
  obtain ⟨U,i,b,t⟩ := w sz cap g tr o s (charge_combined tr o dp m)
    _ ((filter_subset ..).trans a) mass
  obtain ⟨p,ep,max⟩ := exists_max_image U (index T v y) (card_pos.mp (by omega))
  obtain ⟨f,l⟩ := extract_batch tr o (i.trans ((filter_subset ..).trans a)) t
  exact (mem_filter.mp (i ep)).2 ⟨U,i.trans (filter_subset ..),ep,b,f,l,max⟩

end
end OrchardRoots.Grouping

#print axioms OrchardRoots.Grouping.charge_combined
#print axioms OrchardRoots.Grouping.extract_batch
#print axioms OrchardRoots.Grouping.participate
