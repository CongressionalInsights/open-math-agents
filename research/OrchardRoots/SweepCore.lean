import SweepPlane

/-!
# Dense local subfamilies at each scale with a minimum degree at every mark
-/

namespace OrchardRoots.Sweep
open Finset
open scoped Classical
noncomputable section

variable {P I : Type} {A : Finset P} {S : Finset I} {k m R C : ℕ} {H : I → Finset P}

def degree (S : Finset I) (H : I → Finset P) (p : P) := (S.filter fun a => p ∈ H a).card

def Thick (S : Finset I) (H : I → Finset P) (m R : ℕ) : Prop :=
  ∀ a ∈ S, ∀ p ∈ H a, m ≤ R*degree S H p

lemma trim (H : I → Finset P) (sub : ∀ a ∈ S, H a ⊆ A) (R m : ℕ) :
    ∃ U ⊆ S, Thick U H m R ∧ R*S.card ≤ R*U.card + m*A.card := by
  let occ (U : Finset I) := U.biUnion H
  let profit (U : Finset I) : ℤ := ↑(R*U.card) - ↑(m*(occ U).card)
  obtain ⟨U,u,top⟩ := S.powerset.exists_max_image profit (powerset_nonempty S)
  have us := mem_powerset.mp u
  refine ⟨U,us,?_,?_⟩
  · intro a ha p hp
    let V := U.filter (fun j => p ∉ H j)
    have low := top V (mem_powerset.mpr ((filter_subset ..).trans us))
    have diff : (occ V).card + 1 ≤ (occ U).card := by
      have e : occ V ⊂ occ U := by
        constructor
        · intro q hq
          obtain ⟨j,h,t⟩ := mem_biUnion.mp hq
          exact mem_biUnion.mpr ⟨j,(mem_filter.mp h).1,t⟩
        intro s
        obtain ⟨j,h,t⟩ := mem_biUnion.mp (s (mem_biUnion.mpr ⟨a,ha,hp⟩))
        exact (mem_filter.mp h).2 t
      exact card_lt_card e
    have bound := Nat.mul_le_mul_left m diff
    rw [mul_add,mul_one] at bound
    have eq : degree U H p + V.card = U.card := card_filter_add_card_filter_not ..
    have pay := congrArg (R*·) eq
    rw [mul_add] at pay
    unfold profit at low
    omega
  have b := top S (mem_powerset.mpr Subset.rfl)
  have h : occ S ⊆ A := by
    intro p hp
    obtain ⟨a,ha,t⟩ := mem_biUnion.mp hp
    exact sub a ha t
  have bound := Nat.mul_le_mul_left m (card_le_card h)
  unfold profit at b
  omega

def patch (A : Finset P) (S : Finset I) (H : I → Finset P) (k m R : ℕ) (a : I) :=
  ∃ U ⊆ S, a ∈ U ∧ m^2 ≤ R*U.card ∧ Thick U H m R ∧
    ∃ B ⊆ A, B.card ≤ (3*k+1)*m ∧ ∀ u ∈ U, H u ⊆ B

lemma local_loss (V : Cover A S H k m) (R : ℕ) (b : Box) (T : Finset I)
    (sub : T ⊆ S) (idx : ∀ a ∈ T, V.index a = b) (bad : ∀ a ∈ T, ¬ patch A S H k m R a) :
    R*T.card ≤ (3*k+2)*m^2 := by
  have sub' (a : I) (ha : a ∈ T) : H a ⊆ V.sets b := by
    rw [←idx a ha]
    exact V.all _ (sub ha)
  obtain ⟨U,u,d,low⟩ := trim H sub' R m
  have small : R*U.card ≤ m^2 := by
    by_contra! e
    have hi : 0 < R*U.card := lt_of_le_of_lt (Nat.zero_le _) e
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_mul_pos_left hi)
    exact bad _ (u ha) ⟨U,u.trans sub,ha,e.le,d,V.sets b,V.inside b,V.size b,
      fun v hv => sub' _ (u hv)⟩
  exact low.trans ((Nat.add_le_add small (Nat.mul_le_mul_left _ (V.size b))).trans_eq (by ring))

theorem loss (V : Cover A S H k m) (R : ℕ) :
    R*(S.filter fun a => ¬ patch A S H k m R a).card ≤ 5*(3*k+2)*A.card^2 := by
  let T := S.filter fun a => ¬ patch A S H k m R a
  have maps : Set.MapsTo V.index (↑T) (↑(S.image V.index)) :=
    fun _ h => mem_image_of_mem _ (mem_filter.mp h).1
  change R*T.card ≤ _
  rw [card_eq_sum_card_fiberwise maps,mul_sum]
  refine (sum_le_sum (g := fun _ => (3*k+2)*m^2) (fun b _ =>
    local_loss V R b _ ((filter_subset ..).trans (filter_subset ..))
      (fun _ h => (mem_filter.mp h).2) (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2))).trans ?_
  rw [sum_const,smul_eq_mul]
  calc
    _ = (3*k+2)*((S.image V.index).card*m^2) := by ring
    _ ≤ (3*k+2)*(5*A.card^2) := Nat.mul_le_mul_left _ V.number
    _ = _ := by ring

def budget (k C : ℕ) := 10*C*(3*k+2)

theorem half (V : Cover A S H k m) (cp : 0 < C) (mass : A.card^2 ≤ C*S.card) :
    S.card ≤ 2*(S.filter (patch A S H k m (budget k C))).card := by
  have a := (loss V (budget k C)).trans (Nat.mul_le_mul_left _ mass)
  let L := 5*C*(3*k+2)
  have lp : 0 < L := by unfold L; positivity
  let ok := patch A S H k m (budget k C)
  have small : 2*(S.filter fun a => ¬ ok a).card ≤ S.card := by
    apply Nat.le_of_mul_le_mul_left _ lp
    calc
      _ = budget k C * (S.filter fun a => ¬ ok a).card := by unfold L budget; ring
      _ ≤ _ := a.trans_eq (by unfold L;ring)
  change S.card ≤ 2*(S.filter ok).card
  have := S.card_filter_add_card_filter_not ok
  omega

end
end OrchardRoots.Sweep

#print axioms OrchardRoots.Sweep.trim
#print axioms OrchardRoots.Sweep.loss
#print axioms OrchardRoots.Sweep.half
