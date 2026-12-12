import PencilHulls

/-!
# An angular interval through a selected line forces its source group across that line
-/

namespace OrchardRoots.Cuts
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

open Window (Uniform near Listed few_listed Reads)
variable {M H : ℕ} {E : ℝ² → Finset ℝ²}

variable {ι : Type*} {f : Line → ι} {i : ι}

def positive (h : ℝ) (x y : ℝ²) : Bool :=
  decide (coord h (chart y) ≤ coord h (chart x))

def tag (y x : Line → ℝ²) (h : ℝ) (f : Line → ι) (j : Line) :=
  (y j,f j,positive h (x j) (y j))

def level (h : ℝ) (v : Line → ℝ) (l : Line) (q : ℝ²) :=
  val h (v l) (chart q)

def cutsAt (A : Finset Line) (v : Line → ℝ) (h : ℝ) (y x : Line → ℝ²)
    (f : Line → ι) (l : Line) (i : ι) :=
  (∃ j ∈ A, y j = y l ∧ f j = i ∧ level h v l (x j) ≤ level h v l (y l)) ∧
  (∃ k ∈ A, y k = y l ∧ f k = i ∧ level h v l (y l) ≤ level h v l (x k))

def cuts (A : Finset Line) (v : Line → ℝ) (h : ℝ) (y x : Line → ℝ²)
    (f : Line → ι) (l : Line) :=
  (A.image f).filter (cutsAt A v h y x f l)

lemma change_level (p : Trio S T y x z) (o : Ordered S T h v)
    {j : Line} (e : j ∈ T) (same : y j = y l) :
    level h v l (x j) - level h v l (y l) =
      (v l - v j)*(coord h (chart (x j)) - coord h (chart (y j))) := by
  have d := o _ e _ (p.first _ e).1 (p.first _ e).2 _ (p.pivot _ e).1 (p.pivot _ e).2
  rw [← same]
  unfold level Sweep.val
  unfold Sweep.val at d
  linear_combination d

lemma through_cut (p : Trio S T y x z) (o : Ordered S T h v)
    (a : A ⊆ T) {b : Bool}
    (e : spans A v (tag y x h f) (y l,i,b) (v l)) :
    i ∈ cuts A v h y x f l := by
  obtain ⟨⟨j,ej,d,lo⟩,k,ek,w,hi⟩ := e
  simp only [tag,Prod.mk.injEq] at d w
  refine mem_filter.mpr ⟨mem_image.mpr ⟨j,ej,d.2.1⟩,?_⟩
  have hj := change_level p o (a ej) d.1
  have hk := change_level p o (a ek) w.1
  cases b
  · have nj : coord h (chart (x j)) ≤ coord h (chart (y j)) :=
      (show coord h (chart (x j)) < coord h (chart (y j)) by simpa [positive] using d.2.2).le
    have nk : coord h (chart (x k)) ≤ coord h (chart (y k)) :=
      (show coord h (chart (x k)) < coord h (chart (y k)) by simpa [positive] using w.2.2).le
    exact ⟨⟨j,ej,d.1,d.2.1,sub_nonpos.mp (hj.trans_le
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lo) (sub_nonpos.mpr nj)))⟩,
      k,ek,w.1,w.2.1,sub_nonneg.mp (le_trans (mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr hi) (sub_nonpos.mpr nk)) hk.ge)⟩
  have nj : coord h (chart (y j)) ≤ coord h (chart (x j)) := by simpa [positive] using d.2.2
  have nk : coord h (chart (y k)) ≤ coord h (chart (x k)) := by simpa [positive] using w.2.2
  exact ⟨⟨k,ek,w.1,w.2.1,sub_nonpos.mp (hk.trans_le
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) (sub_nonneg.mpr nk)))⟩,
    j,ej,d.1,d.2.1,sub_nonneg.mp (le_trans (mul_nonneg
      (sub_nonneg.mpr lo) (sub_nonneg.mpr nj)) hj.ge)⟩

end
end OrchardRoots.Cuts

#print axioms OrchardRoots.Cuts.through_cut
