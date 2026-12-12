import Focal

/-!
# Short algebraic witnesses that avoid a specified relation
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep

variable {S : Finset ℝ²} {T U D : Finset Line} {p : ℝ²} {L M : Line} {h : ℝ}
variable {v : Line → ℝ} {m k r R C B : ℕ}
variable {y x z : Line → ℝ²} {E : Finset (ℝ² × ℝ²)}

open MvPolynomial
variable {F : Model r} {w : Fin r → ℚ} {c d : Line → Bool} {a : Finset ℝ²}

def scalar (x : Line → ℝ²) (c : Line → Bool) (l : Line) :=
  Balance.coord (chart (x l)) (c l)

def Uses (T : Finset Line) (v : Line → ℝ) (m : ℕ) (E : Finset (ℝ² × ℝ²))
    (y x : Line → ℝ²) (L M : Line) : Prop :=
  M ∈ past T v m (y L) L ∧ y M = y L ∧ ¬ Held E x L M

def Witness (T : Finset Line) (v : Line → ℝ) (m : ℕ) (E : Finset (ℝ² × ℝ²))
    (y x : Line → ℝ²) (c : Line → Bool) (F : Model r) (w : Fin r → ℚ) (L : Line)
    (W : Finset Line) :=
  W.card < r ∧ (∀ M ∈ W, Uses T v m E y x L M) ∧
    scalar x c L ∈ rule F w (W.image (scalar x c))

def Able (T : Finset Line) (v : Line → ℝ) (m : ℕ) (E : Finset (ℝ² × ℝ²))
    (y x : Line → ℝ²) (c : Line → Bool) (F : Model r) (w : Fin r → ℚ) (L : Line) :=
  ∃ W, Witness T v m E y x c F w L W

lemma recover_one (u : Universal R m F) (nz : aeval (fun i => (w i : ℝ)) F ≠ 0)
    (core : Core S T R m L a U) (py : Marked S T y) (px : Marked S T x)
    (ss : D ⊆ U) (inj : Set.InjOn v (↑D))
    (same : ∀ i ∈ D, ∀ j ∈ D, y j = y i)
    (near : ∀ i ∈ D, ∀ j ∈ D, v j < v i → j ∈ past T v m (y i) i)
    (b : Block D v r (fun i j => ¬Held E x i j)) (c : Line → Bool) :
    ∃ M ∈ D, Able T v m E y x c F w M := by
  obtain ⟨V,s,k,h⟩ := b
  obtain ⟨t,q,lt⟩ := ascending (inj.mono s) k
  have obs : Reading S T (fun _ => scalar x c) := fun l hl _ _ _ =>
    ⟨x l,(px _ hl).1,(px _ hl).2,c l,rfl⟩
  have pos : 0 < r := by
    by_contra! non
    have nil : IsEmpty (Fin r) := ⟨fun i => non.not_gt ((Nat.zero_le _).trans_lt i.isLt)⟩
    have z := u.readings obs core (py L (core.sub core.here)).1
      (Y := fun _ => L) (fun _ => core.here) (fun _ => (py L (core.sub core.here)).2)
    exact nz ((Subsingleton.elim _ (fun i => (w i : ℝ))) ▸ z)
  let j : Fin r := ⟨0,pos⟩
  have mem (i) := s (q i)
  have d (i) := py _ (core.sub (ss (mem i)))
  have inc (i) : y (t j) ∈ t i := by rw [same _ (mem i) _ (mem j)];exact (d i).2
  have z := u.readings obs core (d j).1 (fun i => ss (mem i)) inc
  obtain ⟨i,rh⟩ := rule_hit nz z
  refine ⟨t i,mem i,(Iio i).image t,?_,?_,?_⟩
  · exact card_image_le.trans_lt (by rw [Fin.card_Iio];exact i.isLt)
  · intro M g
    obtain ⟨l,hl,rfl⟩ := mem_image.mp g
    have e := lt _ _ (mem_Iio.mp hl)
    exact ⟨near _ (mem i) _ (mem l) e,same _ (mem i) _ (mem l),h _ (q i) _ (q l) e⟩
  exact rh _ (fun l e => mem_image_of_mem _ (mem_image_of_mem t (mem_Iio.mpr e)))

end
end OrchardRoots.History

#print axioms OrchardRoots.History.recover_one
