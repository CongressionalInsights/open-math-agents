import SupplyPacks

/-!
# Arbitrarily long groups avoiding prescribed pairs within a bounded rank interval
-/

namespace OrchardRoots.Grouping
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
open Zone (Good Escape width budget Outside Trapped)
open Gap (index)
variable {d M i g f : ℕ} {F : Tests (Fin i)} {a p q : ℝ²} {ρ t t' : ℝ}
    {E : ℝ² → Finset ℝ²} {Y : Finset ℝ²}

variable {j t₀ n H : ℕ} {N : Finset Line}


def Forces (C n j d H : ℕ) :=
  ∀ {S : Finset ℝ²} {T : Finset Line} {x y z : Line → ℝ²} {h : ℝ}
    {v : Line → ℝ} {E : ℝ² → Finset ℝ²}, H ≤ S.card →
    NonCollinearFor 5 (S : Set ℝ²) → Good S h → Trio S T y x z → Ordered S T h v →
    (∀ q ∈ S, E q ⊆ S) → H*budget E S ≤ S.card^2 →
    ∀ A ⊆ T, S.card^2 ≤ C*A.card →
      ∃ U ⊆ A, U.card = n ∧ Batch T v y x E j d U

lemma base (C j : ℕ) : Forces C 1 j 1 1 := by
  intro S T x y z h v E large _ _ _ _ _ _ A _ mass
  have a : A.Nonempty := card_pos.mp (by
    by_contra! r
    rw [show A.card = 0 by omega,mul_zero] at mass
    exact (Nat.pow_pos (show 0 < S.card from large) (n := 2)).not_ge mass)
  obtain ⟨l,g⟩ := a
  refine ⟨{l},singleton_subset_iff.mpr g,card_singleton _,?_,?_⟩
  · intro p hp q hq
    rw [mem_singleton.mp hp,mem_singleton.mp hq]
    exact ⟨rfl,by omega,by omega⟩
  intro p hp q hq lt
  rw [mem_singleton.mp hp,mem_singleton.mp hq] at lt
  exact (lt_irrefl _ lt).elim

theorem force (n j : ℕ) (jp : 0 < j) (C : ℕ) (cp : 0 < C) :
    ∃ d H : ℕ, 0 < d ∧ 0 < H ∧ Forces C (n+1) j d H := by
  induction n generalizing C with
  | zero => exact ⟨1,1,one_pos,one_pos,base C j⟩
  | succ n ih =>
    obtain ⟨b,s,f,bp,bs,fp,esc⟩ := Zone.escape (2*C) (by positivity)
    let D := tax (2*C) (f+2) (2*b)
    have dp : 0 < D := by unfold D tax; positivity
    obtain ⟨d,H,_,hp,old⟩ := ih D dp
    let g := max (max s j) d
    have a : s ≤ g := (le_max_left ..).trans (le_max_left ..)
    have b' : j ≤ g := (le_max_right ..).trans (le_max_left ..)
    have c : d ≤ g := le_max_right ..
    have gp := jp.trans_le b'
    obtain ⟨J,_,safe⟩ := esc g a
    refine ⟨width f g,max H J,by unfold width;omega,hp.trans_le (le_max_left ..),?_⟩
    intro S T x y z h v E large cap u tr o e m A at' mass
    have cut := safe ((le_max_right ..).trans large) cap u tr o e
      ((Nat.mul_le_mul_right _ (le_max_right ..)).trans m) A at'
    obtain ⟨W,w,count,add⟩ := batch_step tr o at' mass jp b' (bs.trans a) cut
    obtain ⟨U,uw,cu,gp'⟩ := old ((le_max_left ..).trans large) cap u tr o e
      ((Nat.mul_le_mul_right _ (le_max_left ..)).trans m) _ (w.trans at') count
    obtain ⟨l,el,i,ok⟩ := add d (by unfold width;omega) U uw (card_pos.mp (by omega)) gp'
    exact ⟨insert l U,insert_subset el (uw.trans w),by rw [card_insert_of_notMem i,cu],ok⟩

end
end OrchardRoots.Grouping

#print axioms OrchardRoots.Grouping.force
