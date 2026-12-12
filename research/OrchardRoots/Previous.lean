import PencilPartition
import FiniteRule
import TupleEquation

/-!
# Predicting a scalar mark from the previous lines at a fixed point
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep

variable {S : Finset ℝ²} {T U : Finset Line} {p : ℝ²} {L M : Line} {h : ℝ}
variable {v : Line → ℝ} {m k r R C : ℕ}

variable {pivot : Line → ℝ²}

open MvPolynomial

variable {F : Model r} {w : Fin r → ℚ} {x : ℝ² → Line → ℝ}

def Reading (S : Finset ℝ²) (T : Finset Line) (x : ℝ² → Line → ℝ) :=
  ∀ L ∈ T, ∀ p ∈ S, p ∈ L →
    ∃ q ∈ S, q ∈ L ∧ ∃ c, Balance.coord (chart q) c = x p L

def forecasts (T : Finset Line) (v : Line → ℝ) (m : ℕ) (x : ℝ² → Line → ℝ)
    (F : Model r) (w : Fin r → ℚ) (p : ℝ²) (L : Line) :=
  rule F w ((past T v m p L).image (x p))

def missed (S : Finset ℝ²) (T : Finset Line) (v : Line → ℝ) (m : ℕ)
    (x : ℝ² → Line → ℝ) (F : Model r) (w : Fin r → ℚ) :=
  T.filter fun L => ∃ p ∈ S, p ∈ L ∧ x p L ∉ forecasts T v m x F w p L

def Universal (R m : ℕ) (F : Model r) :=
  ∀ {B S : Finset ℝ²} {T U : Finset Line} {L : Line}, Core S T R m L B U →
    ∀ l : Fin r → B, ∀ c : Fin r → Bool, aeval (Balance.choice (Balance.points B) l c) F = 0

lemma Universal.readings (uni : Universal R m F) (obs : Reading S T x)
    {B : Finset ℝ²} (core : Core S T R m L B U)
    {p : ℝ²} (hp : p ∈ S) {Y : Fin r → Line} (mem : ∀ i, Y i ∈ U)
    (inc : ∀ i, p ∈ Y i) : aeval (fun i => x p (Y i)) F = 0 := by
  choose q hQ qL c e using fun i => obs _ (core.sub (mem i)) _ hp (inc i)
  let l : Fin r → B := fun i => ⟨q i,(core.all _ (mem i)).2 _ (hQ i) (qL i)⟩
  rw [show (fun i => x p (Y i)) = Balance.choice (Balance.points B) l c
      from funext fun i => (e i).symm]
  exact uni core l c

lemma ascending {D : Finset Line} (inj : Set.InjOn v (↑D)) (n : r ≤ D.card) :
    ∃ Y : Fin r → Line, (∀ i, Y i ∈ D) ∧ ∀ i j, i < j → v (Y i) < v (Y j) := by
  have z : r ≤ (D.image v).card := by rw [card_image_of_injOn inj];exact n
  obtain ⟨Z,a,e⟩ := exists_subset_card_eq z
  choose Y hY eq using fun i => mem_image.mp (a (Z.orderEmbOfFin_mem e i))
  exact ⟨Y,hY,fun i j lt => by rw [eq i,eq j];exact (Z.orderEmbOfFin e).strictMono lt⟩

lemma few_misses (u : Universal R m F) (nz : aeval (fun i => (w i : ℝ)) F ≠ 0)
    (o : Ordered S T h v) (sub : ∀ l ∈ T, l ∈ four S) (obs : Reading S T x)
    (g : Partition S T v m pivot) (a : Marked S T pivot)
    {B : Finset ℝ²} (core : Core S T R m L B U) {D : Finset Line} (ss : D ⊆ U)
    (same : ∀ l ∈ D, ∀ q ∈ D, g.key l = g.key q)
    (bad : ∀ l ∈ D, x (pivot l) l ∉ forecasts T v m x F w (pivot l) l) :
    D.card ≤ r := by
  have subD := ss.trans core.sub
  have eq (l) (hl : l ∈ D) (q) (hq : q ∈ D) : pivot l = pivot q :=
    chart.injective ((g.anchor _ (subD hl)).symm.trans ((congrArg (fun k : Key Pt => k.1.1)
      (same l hl q hq)).trans (g.anchor _ (subD hq))))
  have inst : Set.InjOn v (↑D) := by
    intro l hl q hq e
    obtain ⟨sp,lp⟩ := a _ (subD hl)
    exact o.unique sub sp (subD hl) lp (subD hq) ((eq l hl q hq).symm ▸ (a _ (subD hq)).2) e
  by_contra! more
  obtain ⟨l,hl⟩ := card_pos.mp ((Nat.zero_le _).trans_lt more)
  obtain ⟨Y,mem,lt⟩ := ascending inst more.le
  have inc (i) : pivot l ∈ Y i :=
    eq _ (mem i) _ hl ▸ (a _ (subD (mem i))).2
  have zero := u.readings obs core (a _ (subD hl)).1 (fun i => ss (mem i)) inc
  obtain ⟨i,hit⟩ := rule_hit nz zero
  have miss := bad _ (mem i)
  rw [eq _ (mem i) _ hl] at miss
  apply miss
  apply hit
  intro j ji
  have old := g.close _ (subD (mem i)) _ (subD (mem j))
    (same _ (mem i) _ (mem j)) (lt j i ji)
  rw [eq _ (mem i) _ hl] at old
  exact mem_image_of_mem _ old

end
end OrchardRoots.History

#print axioms OrchardRoots.History.few_misses
