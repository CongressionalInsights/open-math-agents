import ZoneFamily

/-!
# Many different witnesses between the two ends of a single pencil
-/

namespace OrchardRoots.Broad
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Track (Busy supports star dense_restriction)
open Freeze (touches)
open Shift (Tests)
open Recover (Works length)
open Gap (step cost)

variable {S B Y Z W A : Finset ℝ²} {T U V N : Finset Line}
  {l k : Line} {p q : ℝ²} {m n i L R C H : ℕ}
variable {t r : ℕ} {D : Tests (Fin (length L))}

open History (Partition Ordered Trio Marked zone position position_inj)
open Window (inZone sample size_sample zoneRate)
open Gap (Earlier index)
variable {X G : Finset ℝ²} {A₀ V₀ : Finset Line}
   {x y z : Line → ℝ²} {h : ℝ} {v : Line → ℝ} {g K : ℕ}
   {P : Partition S T v m y} {c : Box}

open Zone (Good relative relative_value allInputs Prior budget Wires)
variable {d M : ℕ} {F : Tests (Fin r)} {a : ℝ²} {ρ s : ℝ} {E : ℝ² → Finset ℝ²}

open Grouping (Close nearby unique)
variable {j i₀ : Line} {f : ℕ}

open scoped symmDiff
variable {b e N₀ : ℕ} {I : ℝ² → Finset (Finset ℝ²)} {τ σ : ℝ}

open Band (above Near Fits)
variable {Q : Finset ℝ²} {𝓕 : Finset (Finset ℝ²)} {j₁ j₂ : Line}


lemma rich_fiber (tr : Trio S T y x z) (vt : V ⊆ T) (sup : supports S A V)
    (w : Piece A V m R B U) (large : 8*R^2 ≤ m) :
    ∃ W ⊆ U, 8 ≤ W.card ∧ B.card ≤ R*W.card ∧
      (∀ j ∈ W, ∀ l ∈ W, y j = y l) ∧ ∀ j ∈ W, x j ∈ B := by
  have bz := card_pos.mpr w.nonempty
  have maps : Set.MapsTo y ↑U ↑B := by
    intro l el
    have e := w.sub el
    have t := tr.pivot _ (vt e)
    exact (w.all _ el).2 _ ((sup _ e).2 _ t.1 t.2) t.2
  obtain ⟨p,_,top⟩ := exists_max_image B (fun p => (U.filter fun l => y l = p).card) w.nonempty
  let W := U.filter fun l => y l = p
  have n : U.card ≤ B.card*W.card := by
    rw [card_eq_sum_card_fiberwise maps]
    refine (sum_le_sum top).trans_eq ?_
    rw [sum_const,smul_eq_mul]
  have lo : B.card ≤ R*W.card := by
    apply Nat.le_of_mul_le_mul_left _ bz
    rw [←sq]
    exact ((Nat.le_add_left _ _).trans w.mass).trans ((Nat.mul_le_mul_left _ n).trans_eq
      (mul_left_comm ..))
  have mB := w.large
  have high : 8 ≤ W.card := by
    have r : 0 < R := Nat.pos_of_mul_pos_right (bz.trans_le lo)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < R^2 by positivity)
    rw [mul_comm _ 8]
    exact large.trans (mB.trans ((Nat.mul_le_mul_left R lo).trans_eq (by ring)))
  refine ⟨W,filter_subset ..,high,lo,
    fun _ i _ j => (mem_filter.mp i).2.trans (mem_filter.mp j).2.symm,?_⟩
  intro j e
  have eu := (mem_filter.mp e).1
  have ev := w.sub eu
  have t := tr.first _ (vt ev)
  exact (w.all _ eu).2 _ ((sup _ ev).2 _ t.1 t.2) t.2

lemma inside_fiber (tr : Trio S T y x z) (o : Ordered S T h v) (vt : V ⊆ T)
    (same : ∀ j ∈ V, ∀ l ∈ V, y j = y l) (big : 8 ≤ V.card) :
    ∃ l ∈ V, ∃ k ∈ V, ∃ X ⊆ V.image x, V.card ≤ X.card+2 ∧
      ∀ q ∈ X, ∃ j ∈ V, q = x j ∧ v l < v j ∧ v j < v k := by
  have nz := card_pos.mp (show 0 < V.card by omega)
  obtain ⟨l,i,lo⟩ := exists_min_image V v nz
  obtain ⟨k,h,hi⟩ := exists_max_image V v nz
  let Y := (V.erase l).erase k
  have yv : Y ⊆ V := (erase_subset ..).trans (erase_subset ..)
  have hix : Set.InjOn x ↑V := by
    intro a ea b eb eq
    have e := vt ea
    have g := vt eb
    refine (line_through (tr.sub _ e) (tr.first _ e).2 (tr.pivot _ e).2 (tr.xy _ e)).symm.trans ?_
    rw [eq,same a ea b eb]
    exact line_through (tr.sub _ g) (tr.first _ g).2 (tr.pivot _ g).2 (tr.xy _ g)
  have hiv : Set.InjOn v ↑V := by
    intro a ea b eb eq
    have u := tr.pivot _ (vt ea)
    have d := tr.pivot _ (vt eb)
    exact o.unique tr.sub u.1 (vt ea) u.2 (vt eb) ((same a ea b eb).symm ▸ d.2) eq
  refine ⟨l,i,k,h,Y.image x,image_subset_image yv,?_,?_⟩
  · rw [card_image_of_injOn (hix.mono (coe_subset.mpr yv))]
    have u := card_erase_of_mem i
    have g : (V.erase l).card ≤ ((V.erase l).erase k).card+1 := by
      by_cases j : k ∈ V.erase l
      · rw [card_erase_of_mem j];omega
      rw [erase_eq_of_notMem j];omega
    unfold Y
    omega
  intro q e
  obtain ⟨j,a,rfl⟩ := mem_image.mp e
  obtain ⟨jk,b⟩ := mem_erase.mp a
  obtain ⟨jl,ev⟩ := mem_erase.mp b
  exact ⟨j,ev,rfl,lt_of_le_of_ne (lo j ev) (fun w => jl (hiv ev i w.symm)),
    lt_of_le_of_ne (hi j ev) (fun w => jk (hiv ev h w))⟩

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.rich_fiber
#print axioms OrchardRoots.Broad.inside_fiber
