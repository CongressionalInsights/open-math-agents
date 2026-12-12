import ShallowWindows
import SeparatedPast

/-!
# Relative heights in a pencil of the original sample
-/

namespace OrchardRoots.Zone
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
open Wires
variable {d M i g f : ℕ} {F : Tests (Fin i)} {a p q : ℝ²} {ρ t t' : ℝ}
    {E : ℝ² → Finset ℝ²} {Y : Finset ℝ²}


def relative (h ρ : ℝ) (a : ℝ²) : Wires ℝ² where
  speed := fun q => ρ * (coord h (chart q) - coord h (chart a))
  offset := fun q => ρ * ((chart q).2 - (chart a).2)

lemma relative_value (h ρ : ℝ) (a q : ℝ²) (t : ℝ) :
    (relative h ρ a).value q t =
      ρ * (val h t (chart q) - val h t (chart a)) := by
  simp only [Wires.value,relative,Sweep.val]
  ring

def Good (S : Finset ℝ²) (h : ℝ) := Set.InjOn (coord h) (↑(S.image chart))

lemma Good.injective (g : Good S h) (ep : p ∈ S) (eq : q ∈ S)
    (e : coord h (chart p) = coord h (chart q)) : p = q :=
  chart.injective (g (mem_image_of_mem _ ep) (mem_image_of_mem _ eq) e)

lemma relative_inj (u : Good S h) (r : ρ ≠ 0) (a : ℝ²) :
    Set.InjOn (relative h ρ a).speed ↑S := by
  intro p i q j e
  exact u.injective i j (sub_left_inj.mp (mul_left_cancel₀ r e))

lemma relative_cap (c : NonCollinearFor 5 (S : Set ℝ²)) (r : ρ ≠ 0)
    (a : ℝ²) (h : ℝ) : Cap (relative h ρ a) S 4 := by
  intro s b
  let Z := S.filter fun p => (relative h ρ a).value p s = b
  have bound := Sweep.fiber_cap (cap_chart c Subset.rfl) h (fun _ => s) 0
    (b/ρ + val h s (chart a))
  rw [←card_image_of_injective Z chart.injective]
  refine (card_le_card ?_).trans bound
  intro p e
  obtain ⟨q,j,rfl⟩ := mem_image.mp e
  obtain ⟨i,d⟩ := mem_filter.mp j
  refine mem_filter.mpr ⟨mem_image_of_mem _ i,?_⟩
  rw [relative_value] at d
  dsimp only
  rw [←d,mul_div_cancel_left₀ _ r,sub_add_cancel]

lemma unique_time (g : Good S h) (ep : p ∈ S) (eq : q ∈ S) (n : p ≠ q)
    (e : val h t (chart p) = val h t (chart q))
    (j : val h t' (chart p) = val h t' (chart q)) : t = t' := by
  have u : coord h (chart p) - coord h (chart q) ≠ 0 :=
    sub_ne_zero.mpr fun d => n (g.injective ep eq d)
  unfold Sweep.val at e j
  exact mul_right_cancel₀ u (by linarith)

end
end OrchardRoots.Zone

#print axioms OrchardRoots.Zone.relative_inj
#print axioms OrchardRoots.Zone.relative_cap
#print axioms OrchardRoots.Zone.unique_time
