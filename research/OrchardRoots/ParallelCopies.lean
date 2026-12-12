import SecantTypes

/-!
# Repeating a triangle code fixes a homothety

The two marked directions and the pencil of secants constitute a code.
A second secant in the pencil fixes the ratio of the two lengths.
-/
namespace OrchardRoots.Spatial
open Finset Homot
open scoped Classical
noncomputable section

abbrev Base := Space × Space

def direction (x : Base) := dir x.1 x.2
def height (x : Base) := x.1.1 - x.2.1

def factor (x y : Base) :=
  if height x ≠ 0 ∧ height y ≠ 0 then height y / height x else 1

lemma factor_ne (x y : Base) : factor x y ≠ 0 := by
  unfold factor
  split
  · rename_i h
    exact div_ne_zero h.2 h.1
  · exact one_ne_zero

def move (x y : Base) : Homot Space :=
  ⟨factor x y,y.2 - factor x y • x.2,factor_ne x y⟩

lemma move_right (x y : Base) : (move x y).atPoint x.2 = y.2 := by
  change y.2 - factor x y • x.2 + factor x y • x.2 = y.2
  exact sub_add_cancel ..

lemma factor_eq {D : Finset Plane} {x y : Base}
    (vx : valid D x.1 x.2) (vy : valid D y.1 y.2) :
    factor x y * height x = height y := by
  have a : height x ≠ 0 := sub_ne_zero.mpr vx.1
  have b : height y ≠ 0 := sub_ne_zero.mpr vy.1
  rw [factor,if_pos ⟨a,b⟩,div_mul_cancel₀ _ a]

lemma move_eq {x y : Base} {p q : Space} (h : q - y.2 = factor x y • (p-x.2)) :
    (move x y).atPoint p = q := by
  change y.2 - factor x y • x.2 + factor x y • p = q
  rw [smul_sub] at h
  rw [← sub_add_cancel q y.2,h]
  module

lemma move_left {D : Finset Plane} {x y : Base}
    (vx : valid D x.1 x.2) (vy : valid D y.1 y.2)
    (e : direction x = direction y) : (move x y).atPoint x.1 = y.1 := by
  apply move_eq
  rw [along vy.1,along vx.1,← mul_smul]
  change height y • lift (direction y) = (factor x y * height x) • lift (direction x)
  rw [factor_eq vx vy,e]

lemma moves_injective {D : Finset Plane} {x : Base} (vx : valid D x.1 x.2)
    {T : Finset Base} (prop : ∀ y ∈ T, valid D y.1 y.2 ∧ direction x = direction y) :
    Set.InjOn (move x) (↑T) := by
  intro y hy z hz h
  obtain ⟨vy,ey⟩ := prop y hy
  obtain ⟨vz,ez⟩ := prop z hz
  exact Prod.ext (by rw [← move_left vx vy ey,h,move_left vx vz ez])
    (by rw [← move_right x y,h,move_right x z])

def code (x : Base) (q : Space) (D : Finset Plane) : Key :=
  (pencil D x.1 q,direction x,dir q x.2)

lemma ratio {D : Finset Plane} {x : Base} {q : Space} {z : Plane}
    (vx : valid D x.1 x.2) (vq : valid D q x.2) (m : z ∈ pencil D x.1 q) :
    height x * residue (lift (direction x)) z =
      (q.1-x.2.1) * residue (lift (dir q x.2)) z := by
  have h : residue (x.1-x.2) z = residue (q-x.2) z := by
    rw [res_sub,res_sub,(mem_pencil.mp m).2]
  rw [along vx.1,along vq.1,res_lift,res_lift] at h
  exact h

lemma ratio_nz {D : Finset Plane} {x : Base} {q : Space}
    (vx : valid D x.1 x.2) (vq : valid D q x.2)
    (ne : (direction x).1 ≠ (dir q x.2).1) (two : 2 ≤ (pencil D x.1 q).card) :
    ∃ z ∈ pencil D x.1 q, residue (lift (dir q x.2)) z ≠ 0 := by
  by_contra! h
  have eq (z : Plane) (mz : z ∈ pencil D x.1 q) : Through z (direction x) := by
    apply (zero_iff ..).mp
    have a := ratio vx vq mz
    rw [h z mz,mul_zero] at a
    exact (mul_eq_zero.mp a).resolve_left (sub_ne_zero.mpr vx.1)
  obtain ⟨u,hu,w,hw,uw⟩ := one_lt_card.mp two
  exact uw (unique_sec ne (eq u hu) ((zero_iff ..).mp (h u hu))
    (eq w hw) ((zero_iff ..).mp (h w hw)))

/-- Match the third vertex by the same homothety that matches the base. -/
theorem sync {D : Finset Plane} {x y : Base} {q q' : Space}
    (vx : valid D x.1 x.2) (vy : valid D y.1 y.2)
    (vq : valid D q x.2) (vq' : valid D q' y.2)
    (ne : (direction x).1 ≠ (dir q x.2).1) (two : 2 ≤ (pencil D x.1 q).card)
    (e : code x q D = code y q' D) :
    (move x y).atPoint q = q' := by
  have p : pencil D x.1 q = pencil D y.1 q' := congrArg Prod.fst e
  have d : direction x = direction y := congrArg (fun k => k.2.1) e
  have w : dir q x.2 = dir q' y.2 := congrArg (fun k => k.2.2) e
  obtain ⟨z,hz,r⟩ := ratio_nz vx vq ne two
  have a := ratio vx vq hz
  have b := ratio vy vq' (p ▸ hz : z ∈ pencil D y.1 q')
  rw [← d,← w,← factor_eq vx vy,mul_assoc,a,← mul_assoc] at b
  have eq := mul_right_cancel₀ r b
  apply move_eq
  rw [along vq'.1,along vq.1,w,← mul_smul,eq]

end
end OrchardRoots.Spatial
