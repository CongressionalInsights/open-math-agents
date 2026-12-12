import PivotOnly
import PinnedDensity

/-!
# After arbitrary deletions, few labels lack access to a fixed small dense block
-/

namespace OrchardRoots.Recover
open Finset Motion Balance Freeze Shift Track
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four Core)

variable {S B Y W A Z : Finset ℝ²} {T U V : Finset Sweep.Line} {l k : Sweep.Line}
  {C m M r h : ℕ} {D : Tests (Fin r)} {a : Fin r → ℝ} {p x z : ℝ²} {g : ℝ² → ℝ²}

/-- A certificate on a bounded part of the original configuration. -/
def Patch (S Y : Finset ℝ²) (T : Finset Sweep.Line) (R m : ℕ) (x : ℝ²) :=
  ∃ l B U, Core S T R m l B U ∧ (∀ j ∈ U, touches Y j) ∧ x ∈ B

def remote (S W : Finset ℝ²) (T : Finset Sweep.Line) (R m : ℕ) :=
  (S \ W).filter fun x => ¬Patch S S (T.filter (Sweep.free W)) R m x

lemma remote_cost (sub : ∀ l ∈ T, l ∈ four S)
    (busy : Busy S T C) (w : 2*C*W.card ≤ S.card) (h m : ℕ) :
    (remote S W T h m).card * S.card ≤
      8*C*((T.filter (Sweep.free W)).filter (touches (remote S W T h m))).card := by
  let R := remote S W T h m
  let H := T.filter (Sweep.free W)
  let Q := flags R H
  have apart (x) (e : x ∈ R) : x ∈ S ∧ x ∉ W :=
    mem_sdiff.mp (mem_filter.mp e).1
  have bounded : Q.card ≤ (H.filter (touches R)).card * 4 := by
    refine per_line sub (fun e he => ?_) (fun e he => ?_)
    · obtain ⟨⟨t,q⟩,o⟩ := mem_flags.mp he
      exact mem_flags.mpr ⟨⟨(mem_filter.mp t).1,(apart _ q).1⟩,o⟩
    obtain ⟨⟨t,q⟩,o⟩ := mem_flags.mp he
    exact mem_filter.mpr ⟨t,e.2,q,o⟩
  have bound (x) (e : x ∈ R) :
      S.card ≤ 2*C*(Q.filter (fun t => t.2 = x)).card := by
    have lo := (busy x (apart x e).1).trans
      (Nat.mul_le_mul_left _ (Sweep.lost_at sub (apart x e).2))
    have a : (star H x).card ≤ (Q.filter (fun t => t.2 = x)).card := by
      apply card_le_card_of_injOn (fun l => (l,x))
      · intro l hl
        obtain ⟨t,c⟩ := mem_filter.mp hl
        exact mem_filter.mpr ⟨mem_flags.mpr ⟨⟨t,e⟩,c⟩,rfl⟩
      exact fun _ _ _ _ b => congrArg Prod.fst b
    apply le_trans _ (Nat.mul_le_mul_left (2*C) a)
    change S.card ≤ C*((star H x).card + W.card) at lo
    nlinarith only [lo,w]
  have cnt : Q.card = ∑ x ∈ R, (Q.filter fun t => t.2 = x).card :=
    card_eq_sum_card_fiberwise (f := Prod.snd) (fun _ e => (mem_flags.mp e).1.2)
  calc
    R.card * S.card = ∑ _ ∈ R, S.card := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ x ∈ R, 2*C*(Q.filter fun t => t.2 = x).card := sum_le_sum bound
    _ = 2*C*Q.card := by rw [cnt,mul_sum]
    _ ≤ 8*C*(H.filter (touches R)).card :=
      (Nat.mul_le_mul_left _ bounded).trans_eq (by ring)

lemma few_remote (sub : ∀ l ∈ T, l ∈ four S) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (busy : Busy S T C) (cp : 0 < C) (w : 2*C*W.card ≤ S.card)
    (mp : 0 < m) (mn : m ≤ S.card) :
    4*C*(remote S W T (140*(32*C*C)) m).card < S.card := by
  let K := 32*C*C
  let R := remote S W T (140*K) m
  let H := T.filter (Sweep.free W)
  let F := H.filter (touches R)
  have small : K*F.card < S.card^2 := by
    by_contra! n
    have sub' : ∀ l ∈ F, l ∈ four S := fun _ a => sub _ (mem_filter.mp (mem_filter.mp a).1).1
    obtain ⟨l,B,U,core⟩ := dense_patch cap sub' (show 0 < K by unfold K;positivity) n mp mn
    obtain ⟨x,xr,xl⟩ := (mem_filter.mp (core.sub core.here)).2
    have xs := (mem_sdiff.mp (mem_filter.mp xr).1).1
    have k : Core S H (140*K) m l B U := { core with sub := core.sub.trans (filter_subset ..) }
    apply (mem_filter.mp xr).2
    refine ⟨l,B,U,k,?_,(core.all _ core.here).2 _ xs xl⟩
    intro u e
    obtain ⟨y,hy,on⟩ := (mem_filter.mp (core.sub e)).2
    exact ⟨y,(mem_sdiff.mp (mem_filter.mp hy).1).1,on⟩
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le S.card)
  calc
    4*C*R.card*S.card = 4*C*(R.card*S.card) := mul_assoc .. 
    _ ≤ 4*C*(8*C*F.card) := Nat.mul_le_mul_left _ (remote_cost sub busy w _ _)
    _ = K*F.card := by unfold K; ring
    _ < S.card*S.card := by rwa [←sq]

end
end OrchardRoots.Recover

#print axioms OrchardRoots.Recover.few_remote
