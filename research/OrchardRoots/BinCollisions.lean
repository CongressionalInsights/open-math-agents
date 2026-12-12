import SignedBins

/-!
# The cost of having many lines in agreement on two bins
-/

namespace OrchardRoots.Vista
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Trio Ordered Marked position)
open Zone (Good budget)
open Gap (index)
open OneCurve (key serial group friends)
open Broad (collisions Conflict seen)
open Belt (dist triangle)
open OrchardRoots.Flow (visible)
open scoped symmDiff
variable {S X Y : Finset ℝ²} {T U : Finset Line} {p q a : ℝ²}
    {y x z : Line → ℝ²} {l j k : Line} {v : Line → ℝ} {u h w s t b c : ℝ}
    {d g m n C J K N : ℕ} {B A : Line → ℕ}

def idBin (S : Finset ℝ²) (T : Finset Line) (v : Line → ℝ) (y x : Line → ℝ²)
    (h b c : ℝ) (g : ℕ) (l : Line) :=
  (y l, sweepBin T S v y b g l, pointBin S h c x g l)

lemma bin_conflict (tr : Trio S T y x z) (gp : 0 < g)
    (e : l ∈ T) (a : j ∈ T) (id : idBin S T v y x h b c g j = idBin S T v y x h b c g l)
    (le : index T v y j < index T v y l) : Conflict S (friends S h g) T v y g l j := by
  obtain ⟨same,u⟩ := Prod.mk.inj id
  obtain ⟨i,k⟩ := Prod.mk.inj u
  exact ⟨⟨same,le,within_bin gp (bin_eq (rank_le tr e) (rank_le tr a) i.symm)⟩,
    x l,(tr.first _ e).1,(tr.first _ e).2,tr.xy _ e,x j,
    mem_filter.mpr ⟨(tr.first _ a).1,bin_eq (card_filter_le ..) (card_filter_le ..) k⟩,
    (tr.first _ a).1,(tr.first _ a).2,same ▸ tr.xy _ a⟩

lemma short_range (s : n < 2*J*g) : n/g < 2*J+1 := by
  have gp : 0 < g := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at s;omega
  have := (Nat.div_lt_iff_lt_mul gp).mpr s
  omega

theorem bin_traffic (tr : Trio S T y x z) (o : Ordered S T h v)
    (bp : b ≠ 0) (cp : c ≠ 0) (gp : 0 < g)
    (ng : S.card < 2*J*g)
    (err : ∀ l ∈ T, (T.filter (Exceptions h b c v y x l)).card ≤ d) (k : ℕ) :
    k*T.card ≤ k*(S.card*(2*J+1)*d+2*(S.card*(2*J+1))*k)
      + collisions S (friends S h g) T T v y g := by
  let f := idBin S T v y x h b c g
  let price := fun l => (T.filter (Conflict S (friends S h g) T v y g l)).card
  obtain ⟨U,ut,mass,small⟩ := trim_order (m := 2*J+1) (signed_price tr bp cp err g)
    (fun j ej => (tr.pivot _ ej).1)
    (fun j _ => (bin_le _ (card_filter_le ..)).trans_lt (short_range ng))
    (fun j ej => (bin_le _ (rank_le tr ej)).trans_lt (short_range ng))
  have inj : ∀ l ∈ T, ∀ j ∈ T, f l = f j → index T v y l = index T v y j → l = j :=
    fun l el j ej eq => Grouping.unique tr o Subset.rfl l el j ej (congrArg Prod.fst eq)
  have cost : ∀ l ∈ T, (T.filter fun j => f j = f l ∧ index T v y j < index T v y l).card ≤
      price l := by
    intro l e
    apply card_le_card
    intro j a
    obtain ⟨a,e',le⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨a,bin_conflict tr gp e a e' le⟩
  have xbound := key_budget (c := price) ut inj cost k
  change (U.image f).card ≤ _ at small
  have z := Nat.mul_le_mul_left k (Nat.mul_le_mul_right k small)
  refine (Nat.mul_le_mul_left k mass).trans ?_
  rw [mul_add,mul_add k (S.card*(2*J+1)*d)]
  unfold collisions
  change _ ≤ _ + ∑ j ∈ T, price j
  omega

end
end OrchardRoots.Vista

#print axioms OrchardRoots.Vista.bin_conflict
#print axioms OrchardRoots.Vista.bin_traffic
