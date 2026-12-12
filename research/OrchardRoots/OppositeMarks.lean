import WindowCount

/-!
# Algebraic prediction across different marked roles on almost every original line
-/

namespace OrchardRoots.Window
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

def Uniform (D : Tests (Fin r)) (C b s : ℕ) : Prop :=
  ∀ {S : Finset ℝ²} {T : Finset Line} {x y z : Line → ℝ²} {h : ℝ}
    {v : Line → ℝ} {m : ℕ}, NonCollinearFor 5 (S : Set ℝ²) →
    Trio S T y x z → Ordered S T h v → s ≤ m → m ≤ S.card →
    ∀ A ⊆ T, S.card^2 ≤ C*A.card →
      ∃ l ∈ A, Reads T A v y x z D m b l

/-- Every dense subfamily contains an original target recoverable from
source marks of other members of that same subfamily. -/
theorem uniform (C : ℕ) (cp : 0 < C) :
    ∃ b s : ℕ, 0 < b ∧ b ≤ s ∧ ∃ r : ℕ, ∃ D : Tests (Fin r), Uniform D C b s := by
  obtain ⟨K,kp,ex⟩ := extraction (26 + zoneRate C) (10*C) (by omega) (by positivity)
  have rp : 0 < rate K := by unfold rate;positivity
  have u : 0 < unitCost K := by unfold unitCost;positivity
  obtain ⟨d,_,D,reg,_⟩ := Recover.works _ rp
  refine ⟨unitCost K,max (unitCost K) (2*K*d),u,le_max_left ..,_,D,?_⟩
  intro S T x y z h v m cap p o lo hi A at' mass
  have mp := u.trans_le ((le_max_left ..).trans lo)
  obtain ⟨g⟩ := History.partition cap o p.sub p.pivot mp hi
  obtain ⟨V,e,q,B,U,a,r⟩ := cross_pairs p g ex at' (mp.trans_le hi) mp mass
  exact r.one_reading p o cap g mp kp at' e a q reg ((le_max_right ..).trans lo)

lemma Uniform.few (u : Uniform D C b s)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (p : Trio S T y x z)
    (o : Ordered S T h v) (lo : s ≤ m) (hi : m ≤ S.card) (at' : A ⊆ T) :
    C*(A.filter fun l => ¬Reads T A v y x z D m b l).card < S.card^2 := by
  by_contra! mass
  obtain ⟨l,e,k⟩ := u cap p o lo hi _ ((filter_subset ..).trans at') mass
  exact (mem_filter.mp e).2 (k.larger (filter_subset ..))

/-- A single menu and deletion rate work at every permitted angular window.
Both coordinates of the target are detected. -/
theorem opposite (C : ℕ) (cp : 0 < C) :
    ∃ b s : ℕ, 0 < b ∧ b ≤ s ∧ ∃ r : ℕ, ∃ D : Tests (Fin r),
      ∀ {S : Finset ℝ²} {T : Finset Line} {x y z : Line → ℝ²} {h : ℝ}
        {v : Line → ℝ} {m : ℕ}, NonCollinearFor 5 (S : Set ℝ²) →
        Trio S T y x z → Ordered S T h v → s ≤ m → m ≤ S.card →
        ∀ A ⊆ T,
          C*(A.filter fun l => ¬Reads T A v y x z D m b l).card < S.card^2 ∧
          ∀ l ∈ A, ∀ Q : Finset ℝ², (∀ q ∈ Q, Possible T A v y x D m l q) →
            Q.card ≤ (4*m)^r * (Freeze.degree D)^2 := by
  obtain ⟨b,s,bp,en,r,D,u⟩ := uniform C cp
  refine ⟨b,s,bp,en,r,D,?_⟩
  intro S T x y z h v m cap p o lo hi A at'
  exact ⟨u.few cap p o lo hi at',fun _ e => window_count p o (at' e) m D⟩

end
end OrchardRoots.Window

#print axioms OrchardRoots.Window.uniform
#print axioms OrchardRoots.Window.opposite
