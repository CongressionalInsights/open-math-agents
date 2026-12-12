import LayerPoints

/-!
# The original incidences give three ordered pairs of consistent endpoint lists
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four)
open History (Trio)
variable {S : Finset ℝ²} {T U : Finset Sweep.Line} {l r : Sweep.Line}
  {x z q : Sweep.Line → ℝ²} {g : ℝ² → ℝ²} {L : Sweep.Line → Sweep.Line}
  {f : Fin 7 → ℝ² → ℝ²} {w : Fin 7 → Sweep.Line → Sweep.Line}

lemma copy_table (o : Copies S T q f w) (b : Trio S T q x z) :
    ∃ s, Table (pool S f) T (entry f x) (entry f z) (chart ∘ q) s := by
  have coef (a) (ha : a ∈ T) (i) :
      ∃ t : ℝ, t ≠ 0 ∧ 1-t ≠ 0 ∧
        entry f x a i-chart (q a) = (1-t) • (entry f x a i-entry f z a i) ∧
        entry f z a i-chart (q a) = (-t) • (entry f x a i-entry f z a i) := by
    have h := o.place i
    have one := b.first a ha
    have two := b.last a ha
    have piv := b.pivot a ha
    have r : f i (x a) ≠ q a := by
      rw [←h.fix a ha]
      exact h.inj.ne one.1 piv.1 (b.xy a ha)
    have t : f i (z a) ≠ q a := by
      rw [←h.fix a ha]
      exact h.inj.ne two.1 piv.1 (b.zy a ha)
    refine coefficient (chart.injective.ne r) (chart.injective.ne t) (line_chart ?_)
    rw [line_through (h.rich a ha) (h.map _ ha _ two.1 two.2) (h.map _ ha _ one.1 one.2)
      (h.inj.ne two.1 one.1 (b.xz _ ha).symm)]
    rw [←h.fix a ha]
    exact h.map _ ha _ piv.1 piv.2
  choose! s e using coef
  refine ⟨s,fun _ h i => enter f (b.first _ h).1 i,fun _ h i => enter f (b.last _ h).1 i,
    fun _ h => pivot_in o h,?_,?_,?_,?_,?_⟩
  · intro a ha
    exact ⟨fun i => (e a ha i).2.2,fun i => (e a ha i).1,fun i => (e a ha i).2.1,
      fun _ _ t => entry_fan o b ha t⟩
  · intro a ha c hc i eq
    funext r
    unfold entry
    rw [entry_same o b.first ha hc i eq]
  · intro a ha c hc i eq
    funext r
    unfold entry
    rw [entry_same o b.last ha hc i eq]
  · intro a ha c hc eq d
    exact b.unique ha hc (entry_same o b.first ha hc 0 (congrFun eq 0))
      (entry_same o b.last ha hc 0 (congrFun d 0))
  intro a ha c hc eq d
  have t : q a = q c := chart.injective d
  rw [←line_through (b.sub a ha) (b.first _ ha).2 (b.pivot _ ha).2 (b.xy _ ha),
    entry_same o b.first ha hc 0 (congrFun eq 0),t]
  exact line_through (b.sub c hc) (b.first _ hc).2 (b.pivot _ hc).2 (b.xy _ hc)

lemma mark_roles (sub : ∀ l ∈ T, l ∈ four S) (piv : History.Marked S T q) :
    ∃ u : Fin 3 → Sweep.Line → ℝ²,
      (∀ i, History.Marked S T (u i)) ∧
      ∀ i j, i ≠ j → Trio S T q (u i) (u j) := by
  let B (l : Sweep.Line) := (S.filter fun v => v ∈ l).erase (q l)
  have fin (l) (hl : l ∈ T) : (B l).card = 3 := by
    unfold B
    rw [card_erase_of_mem (mem_filter.mpr (piv l hl)),four_points (sub l hl)]
  have get (l) (hl : l ∈ T) : ∃ g : Fin 3 → ℝ², Function.Injective g ∧ ∀ i, g i ∈ B l := by
    let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥(B l) = 3 by
      rw [Fintype.card_coe,fin _ hl])).symm
    exact ⟨Subtype.val ∘ e,Subtype.val_injective.comp e.injective,fun i => (e i).property⟩
  choose! g inj h using get
  have first (i : Fin 3) : History.Marked S T (fun l => g l i) :=
    fun l hl => mem_filter.mp (mem_erase.mp (h _ hl i)).2
  exact ⟨fun i l => g l i,first,fun i j ne => ⟨sub,piv,first i,first j,
    fun l hl => (mem_erase.mp (h l hl i)).1,fun l hl => (mem_erase.mp (h l hl j)).1,
    fun _ hl => (inj _ hl).ne ne⟩⟩

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.copy_table
#print axioms OrchardRoots.Track.mark_roles
