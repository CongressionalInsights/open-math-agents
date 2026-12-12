import PivotTail

/-!
# Uniform recovery of an entire angular group from any positive proportion of its support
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


theorem pencil (C H : ℕ) (cp : 0 < C) (hp : 0 < H) :
    ∃ t R r : ℕ, 0 < t ∧ ∃ F : Tests (Fin r),
      ∀ {S : Finset ℝ²} {T A : Finset Line} {v : Line → ℝ} {x y z : Line → ℝ²}
        {h : ℝ} {g m : ℕ}, t ≤ g → m = width C*g → m ≤ S.card →
        NonCollinearFor 5 (S : Set ℝ²) → Trio S T y x z → Ordered S T h v → A ⊆ T →
        C*(A.filter fun l => ¬ Robust S T A v y m g H R F l).card < S.card^2 := by
  obtain ⟨rp,wp⟩ := positive cp
  obtain ⟨t,tp,D,w⟩ := spans (ratio C) (13*width C*H) rp (by positivity)
  let R := rounds (ratio C) (13*width C*H)
  refine ⟨t,R,length R,tp,D,?_⟩
  intro S T A v x y z h g m tg mg ms cap tr o sub
  let E := A.filter fun l => ¬ Robust S T A v y m g H R D l
  have ea : E ⊆ A := filter_subset ..
  have at' := ea.trans sub
  have gp := tp.trans_le tg
  have gm : g ≤ m := mg ▸ Nat.le_mul_of_pos_left g wp
  have mp := gp.trans_le gm
  by_contra! mass
  obtain ⟨P⟩ := History.partition cap o tr.sub tr.pivot mp ms
  obtain ⟨c,large,lim⟩ := Window.zone_budget P at' (mp.trans_le ms)
    mass (Window.zone_size P at' tr.sub)
  obtain ⟨B,U,u⟩ := inside_cell tr.sub at' mp large
  obtain ⟨V,vs,vbig,same⟩ := many_keys P at' u lim mp mg
  have ve : V ⊆ E := fun _ a => (mem_filter.mp (u.sub (vs a))).1
  obtain ⟨l,el,W,wv,big,prev⟩ := tail tr o P (ve.trans at') vbig same gp
  have sz := (card_le_card u.subset).trans (size_sample P c)
  refine (mem_filter.mp (ve el)).2 ⟨W,wv.trans (ve.trans ea),big,prev,
    B,u.subset.trans (filter_subset ..),sz,
    below at' u ((insert_subset el wv).trans vs),?_⟩
  intro Y y lo
  apply w u (cap.subset (show (sample P c : Set ℝ²) ⊆ S from fun _ e => (mem_filter.mp e).1))
    (tg.trans gm) Y y
  exact sz.trans (by
    rw [mg,←mul_assoc, mul_assoc (13*width C)]
    exact Nat.mul_le_mul_left _ lo)

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.pencil
