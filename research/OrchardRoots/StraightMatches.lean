import PencilMass
import AxisRecords

/-!
# Three matched positions force a bounded-degree curve when both lists are collinear
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {I B : Type} {s : Finset I} {p q v w : P} {d n k K : ℕ}
variable {a b c : Axis} {H : Finset Axis} {x z : I → Axis}
variable {g : Pencil} {A : Finset P} {y : I → P} {T U : Finset I}

/-- Only the first positions and the pivots need a line cap. No assumption
is made on the line cap or the relative locations of the later positions. -/
theorem three_positions (k K : ℕ) (kp : 0 < k) (pos : 0 < K) :
    ∃ D L N : ℕ, 0 < L ∧
      ∀ {I : Type} {n : ℕ} {s : Finset I} {x z : I → Axis} {y : I → P} {A : Finset P},
      N ≤ n → A.card ≤ n → Capped A k → Records A s x z y → n^2 ≤ K*s.card →
        Found s x z D n L := by
  obtain ⟨M,frame⟩ := frame_bound
  let B := budget M K
  let R := B*(complexity M+3)
  have bp : 0 < B := budget_pos _ _ pos
  have rp : 0 < 2*R := by unfold R; positivity
  obtain ⟨N,small⟩ := Spatial.agreement_sparse k (2*R) kp rp
  refine ⟨complexity M+1,max R (budget M (2*R)),N+1,by omega,?_⟩
  intro I n s x z y A big an cap o mass
  have hn : 0 < n := by omega
  obtain ⟨H,h,T,ts,m,fr⟩ := frame hn mass ((o.cx.count o.mx).trans an)
    ((o.cz.count o.mz).trans an) o.pair o.relation
  have t := o.sub ts
  rcases first_pencil hn m fr h t.first t.last with hit | ⟨g,U,ut,d,carry⟩
  · obtain ⟨W,wt,ds,good⟩ := hit
    exact ⟨W,wt.trans ts,ds.trans (Nat.mul_le_mul_right _ (le_max_left ..)),good⟩
  have us := ut.trans ts
  rcases either_side (fun i => g.carries (x i)) d with ⟨V,vu,mv,both⟩ | ⟨V,vu,mv,off⟩
  · obtain ⟨f,w,nf,nw,b⟩ := (o.sub (vu.trans us)).pencil_bound both (fun i hi => carry i (vu hi))
    exact False.elim ((small n (by omega) A an cap f w (fun i _ => nf i) (fun i _ => nw i)).not_ge
      (mv.trans (Nat.mul_le_mul_left _ b)))
  have vs := vu.trans us
  have v := o.sub vs
  have eq (i) (hi : i ∈ V) : meet (z i) (x i) = 0 := by rw [meet_swap,v.relation _ hi,neg_zero]
  obtain ⟨B,hb,W,wv,mw,e⟩ := frame hn mv ((v.cz.count v.mz).trans an)
    ((v.cx.count v.mx).trans an) (fun i hi j hj z x => v.pair i hi j hj x z) eq
  have w := v.sub wv
  obtain ⟨F,nz,deg,c⟩ := transversal e hb w.last w.first (g := g)
    (fun i hi => (carry _ (vu (wv hi))).1) (fun i hi => (carry _ (vu (wv hi))).2)
    (fun i hi => off i (wv hi))
  exact ⟨W,wv.trans vs,mw.trans (Nat.mul_le_mul_right _ (le_max_right ..)),F,nz,
    Nat.le_succ_of_le deg,c.symm⟩

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.three_positions
