import PencilWindow

/-!
# A sparse partition that respects both the input lines and their local order
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep

variable {S : Finset ℝ²} {T U : Finset Line} {p : ℝ²} {L M : Line} {h : ℝ}
variable {v : Line → ℝ} {m k r R C : ℕ}

variable {pivot : Line → ℝ²}

def zone (u : Key Pt) : Box := (u.1.2,u.2.1)

def Marked (S : Finset ℝ²) (T : Finset Line) (pivot : Line → ℝ²) :=
  ∀ L ∈ T, pivot L ∈ S ∧ pivot L ∈ L

structure Partition (S : Finset ℝ²) (T : Finset Line) (v : Line → ℝ) (m : ℕ)
    (pivot : Line → ℝ²) where
  key : Line → Key Pt
  cells : Box → Finset Pt
  locations : (T.image key).card*m ≤ 74*S.card^2
  count : ((T.image key).image zone).card*m^2 ≤ 5*S.card^2
  size : ∀ b, (cells b).card ≤ 13*m
  holds : ∀ l ∈ T, marks S l ⊆ cells (zone (key l))
  anchor : ∀ l ∈ T, (key l).1.1 = chart (pivot l)
  close : ∀ L ∈ T, ∀ M ∈ T, key L = key M → v M < v L → M ∈ past T v m (pivot L) L

theorem partition (cap : NonCollinearFor 5 (S : Set ℝ²)) (o : Ordered S T h v)
    (sub : ∀ l ∈ T, l ∈ four S) (marksP : Marked S T pivot) (mp : 0 < m)
    (ms : m ≤ S.card) : Nonempty (Partition S T v m pivot) := by
  let A := S.image chart
  have sz : A.card = S.card := card_image_of_injective _ chart.injective
  have ma : m ≤ A.card := ms.trans sz.ge
  obtain ⟨t,mono,all⟩ := timeline (T.image v)
  let n := (T.image v).card
  have dates (L) (l : L ∈ T) := all _ (mem_image_of_mem v l)
  choose! d le time using dates
  let f := fun i => Sweep.val h (t i)
  let z := winding T v t
  have lim : Limited A f 4 := fiber_cap (cap_chart cap Subset.rfl) h t
  have once : Once f := linear_once Prod.snd (coord h) mono
  have ok : Meter A z := meter_of_order sub mono
  let k := fun L => stamp A f z m (chart (pivot L)) (d L)
  have p (L) (l : L ∈ T) : chart (pivot L) ∈ A := mem_image_of_mem _ (marksP L l).1
  have eq (L) : zone (k L) = box A f m (d L) (chart (pivot L)) := rfl
  have booked : T.image k ⊆ stamps A f z m n :=
    image_subset_iff.mpr fun L l => in_stamps (p L l) (le L l)
  have boxes : (T.image k).image zone ⊆ Sweep.boxes A f m n := by
    apply image_subset_iff.mpr
    intro a ha
    obtain ⟨L,l,rfl⟩ := mem_image.mp ha
    rw [eq]
    exact used (le L l)
  refine ⟨k,pool A f m n,?_,?_,pool_le lim mp n,?_,fun _ _ => rfl,?_⟩
  · rw [←sz]
    exact (Nat.mul_le_mul_right _ (card_le_card booked)).trans (stamp_count lim mp ma once ok n)
  · rw [←sz]
    exact (Nat.mul_le_mul_right _ (card_le_card boxes)).trans (boxes_le mp ma once n)
  · intro L l a ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
    obtain ⟨qs,ql⟩ := mem_filter.mp hq
    have e : f (d L) (chart q) = f (d L) (chart (pivot L)) := by
      unfold f
      rw [time L l]
      exact o L l q qs ql _ (marksP L l).1 (marksP L l).2
    refine mem_filter.mpr ⟨mem_image_of_mem _ qs,d L,le L l,?_⟩
    rw [eq]
    unfold Sweep.box
    rw [same_level e]
  intro L l M u matchK lt
  have dp : d M ≤ d L := by
    by_contra! a
    have b := mono a.le
    rw [time L l,time M u] at b
    exact lt.not_ge b
  have same : pivot M = pivot L :=
    chart.injective (congrArg (fun s : Key Pt => s.1.1) matchK.symm)
  have ep : period A f z m (chart (pivot M)) (d M) =
      period A f z m (chart (pivot L)) (d L) :=
    congrArg (fun s : Key Pt => s.2.2) matchK.symm
  rw [same] at ep
  have e := (same_period ok (p _ l) mp dp ep).1
  simp only [z,winding,chart.symm_apply_apply,time L l,time M u] at e
  exact mem_filter.mpr ⟨u,same ▸ (marksP M u).2,lt,e⟩

end
end OrchardRoots.History

#print axioms OrchardRoots.History.partition
