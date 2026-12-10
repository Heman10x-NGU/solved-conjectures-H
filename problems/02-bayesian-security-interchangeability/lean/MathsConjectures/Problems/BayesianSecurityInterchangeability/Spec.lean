module

public import Init

@[expose] public section

namespace Spec

/-- Exact rational number represented as an integer numerator and a positive natural denominator. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def ofInt (z : Int) : Q := ⟨z, 1, Nat.zero_lt_one⟩
def zero : Q := ofInt 0
def one : Q := ofInt 1

def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def eq (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

noncomputable def sumAux : (k : Nat) → (Fin k → Q) → Q
  | 0, _ => zero
  | k + 1, f => add (sumAux k (fun i => f i.castSucc)) (f ⟨k, Nat.lt_succ_self k⟩)

noncomputable def sumFin {k : Nat} (f : Fin k → Q) : Q := sumAux k f

end Q

/-- A Bayesian simple security game (Catcher–Evader game in Li–Conitzer–Korzhyk, IJCAI 2016)
with `m` targets, `n` attacker types, defender resource budget `r`, prior distribution `pi`,
defender payoffs `(dU, dC)` (uncovered / covered), and attacker payoffs `(aU, aC)`. -/
structure SecurityGame where
  m : Nat
  n : Nat
  r : Nat
  pi : Fin n → Q
  dU : Fin m → Q
  dC : Fin m → Q
  aU : Fin n → Fin m → Q
  aC : Fin n → Fin m → Q

/-- Strict validity of a Bayesian simple security game: positive dimensions with `1 ≤ r ≤ m`,
strictly positive type priors summing to `1`, strictly positive defender coverage gain
`dC t > dU t` on every target, and strictly positive attacker coverage penalty
`aU θ t > aC θ t` for every type and target. -/
def SecurityGame.StrictValid (g : SecurityGame) : Prop :=
  0 < g.m ∧ 0 < g.n ∧ 0 < g.r ∧ g.r ≤ g.m ∧
  (∀ θ : Fin g.n, Q.lt Q.zero (g.pi θ)) ∧
  Q.eq (Q.sumFin g.pi) Q.one ∧
  (∀ t : Fin g.m, Q.lt (g.dU t) (g.dC t)) ∧
  (∀ θ : Fin g.n, ∀ t : Fin g.m, Q.lt (g.aC θ t) (g.aU θ t))

/-- Valid defender coverage marginal `c : Fin g.m → Q` with `0 ≤ c t ≤ 1` and `∑ c t = r`. -/
def IsDefenderStrategy (g : SecurityGame) (c : Fin g.m → Q) : Prop :=
  (∀ t : Fin g.m, Q.le Q.zero (c t) ∧ Q.le (c t) Q.one) ∧
  Q.eq (Q.sumFin c) (Q.ofInt g.r)

/-- Valid mixed strategy for a single attacker type: nonnegative weights summing to `1`. -/
def IsTypeStrategy (g : SecurityGame) (q : Fin g.m → Q) : Prop :=
  (∀ t : Fin g.m, Q.le Q.zero (q t)) ∧
  Q.eq (Q.sumFin q) Q.one

/-- Valid attacker strategy profile `p : Fin g.n → Fin g.m → Q`. -/
def IsAttackerStrategy (g : SecurityGame) (p : Fin g.n → Fin g.m → Q) : Prop :=
  ∀ θ : Fin g.n, IsTypeStrategy g (p θ)

/-- Expected utility of attacker type `θ` attacking target `t` under defender coverage `c`:
`aU θ t - (aU θ t - aC θ t) * c t`. -/
def attackerTargetUtil (g : SecurityGame) (c : Fin g.m → Q) (θ : Fin g.n) (t : Fin g.m) : Q :=
  Q.sub (g.aU θ t) (Q.mul (Q.sub (g.aU θ t) (g.aC θ t)) (c t))

/-- Expected utility of attacker type `θ` playing mixed strategy `q` against coverage `c`. -/
noncomputable def attackerMixedUtil (g : SecurityGame) (c : Fin g.m → Q) (θ : Fin g.n) (q : Fin g.m → Q) : Q :=
  Q.sumFin (fun t => Q.mul (q t) (attackerTargetUtil g c θ t))

/-- Expected utility of the defender playing coverage `c` against attacker profile `p`:
`∑_θ pi_θ ∑_t p_{θ,t} (dU t + (dC t - dU t) * c t)`. -/
noncomputable def defenderUtil (g : SecurityGame) (c : Fin g.m → Q) (p : Fin g.n → Fin g.m → Q) : Q :=
  Q.sumFin (fun θ =>
    Q.mul (g.pi θ)
      (Q.sumFin (fun t =>
        Q.mul (p θ t) (Q.add (g.dU t) (Q.mul (Q.sub (g.dC t) (g.dU t)) (c t))))))

/-- `(c, p)` is a Bayes–Nash equilibrium of `g` if both strategies are valid and neither
the defender nor any attacker type has a strictly profitable unilateral deviation. -/
def IsBNE (g : SecurityGame) (c : Fin g.m → Q) (p : Fin g.n → Fin g.m → Q) : Prop :=
  IsDefenderStrategy g c ∧
  IsAttackerStrategy g p ∧
  (∀ c' : Fin g.m → Q, IsDefenderStrategy g c' → Q.le (defenderUtil g c' p) (defenderUtil g c p)) ∧
  (∀ θ : Fin g.n, ∀ q : Fin g.m → Q, IsTypeStrategy g q →
    Q.le (attackerMixedUtil g c θ q) (attackerMixedUtil g c θ (p θ)))

/-- Li–Conitzer–Korzhyk (IJCAI 2016 / arXiv:1602.01896), Theorem 2 (Interchangeability):
For every strictly valid Bayesian simple security game (Catcher–Evader game), if `(c1, p1)`
and `(c2, p2)` are Bayes–Nash equilibria, then `(c1, p2)` is also a Bayes–Nash equilibrium. -/
def Statement : Prop :=
  ∀ (g : SecurityGame), g.StrictValid →
    ∀ c1 p1 c2 p2,
      IsBNE g c1 p1 → IsBNE g c2 p2 → IsBNE g c1 p2

-- Ground controls (positive & negative sanity checks on trivial 1x1 game)
private def trivialGame : SecurityGame :=
  { m := 1, n := 1, r := 1
    pi := fun _ => Q.one
    dU := fun _ => Q.zero
    dC := fun _ => Q.one
    aU := fun _ _ => Q.one
    aC := fun _ _ => Q.zero }

example : trivialGame.StrictValid := by
  refine ⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one, Nat.le_refl 1, ?_, ?_, ?_, ?_⟩
  · intro _; show (0 : Int) * 1 < 1 * 1; omega
  · show ((0 : Int) * 1 + 1 * 1) * 1 = 1 * (1 * 1); omega
  · intro _; show (0 : Int) * 1 < 1 * 1; omega
  · intro _ _; show (0 : Int) * 1 < 1 * 1; omega

example : ¬ IsDefenderStrategy trivialGame (fun _ => Q.zero) := by
  intro ⟨_, hsum⟩
  change ((0 : Int) * 1 + 0 * 1) * 1 = 1 * (1 * 1) at hsum
  omega

end Spec
