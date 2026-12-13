/- Pure executable part. No primality oracle or external search certificate. -/
namespace MarkerSearch

/-- A lower bound for every prime beyond the supplied list. -/
def cutoff : Nat := 10000

/-- Each step tests affordability of the next prime. When it is unaffordable,
    f and q describe all the preceding greedy steps. -/
inductive Window where
  | unknown
  | step (cap f q : Nat) (rest : Window)

def window (L : Nat) : Nat → List Nat → Nat → Nat → Window
  | 0, _, _, _ => .unknown
  | fuel+1, ps, f, q =>
    let p := ps.headD cutoff
    let cap := L / (q * p)
    .step cap f q (if cap = 0 then .unknown
      else window L fuel ps.tail (f * (p-1)) (q * p))

def Window.accept : Window → Nat → Nat → Bool
  | .unknown, _, _ => true
  | .step cap f q rest, a, b =>
    if b ≤ cap then rest.accept a b else decide (a * f ≤ b * q)

/-- Shared bounds at all suffixes. -/
inductive Steps where
  | stop
  | step (p : Nat) (one both : Window) (tail : Steps)

def tables (L : Nat) : List Nat → Steps
  | [] => .stop
  | p :: ps => .step p (window L 32 (p::ps) 1 1)
      (window (L*L) 48 (p::ps) 1 1) (tables L ps)

/-- At a single possible center, use only the primes actually dividing n.
    A missing decision is always treated as a potential hit. -/
def trial (n : Nat) : Steps → Nat → Nat → Bool
  | .stop, _, _ => true
  | .step p w _ tail, a, b =>
    if a ≤ b then true
    else if w.accept a b then
      if n % p = 0 then trial n tail (a * (p-1)) (b*p)
      else trial n tail a b
    else false

inductive Tree where
  | out
  | unknown
  | leaf (t : Steps)
  | fork (w : Window) (p M inv : Nat) (skip take : Tree)

def findInv (p x : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if x * (i+1) % p = 1 then i+1 else findInv p x i

/-- Branch on the union of the two sets of factors. Both signs can use
    the same subtree, modulus and checked inverse. -/
def build (L : Nat) : Steps → Nat → Nat → Tree
  | .stop, _, _ => .unknown
  | .step p w v tail, a, b =>
    if v.accept a b then
      let M := 2*b
      if L ≤ M then .leaf (.step p w v tail)
      else
        let i := findInv p (M % p) p
        if M * i % p = 1 then
          .fork w p M i (build L tail a b) (build L tail (a*(p-1)) (b*p))
        else .unknown
    else .out

def liftRoot (r M p i z : Nat) : Nat :=
  r + M * (((p - r % p + z) * i) % p)

/-- True means that a possible solution remains. Only false proves exclusion. -/
def walk (L : Nat) : Tree → Nat → Nat → Nat → Nat → Nat → Bool
  | .out, _, _, _, _, _ => false
  | .unknown, _, _, _, _, _ => true
  | .leaf t, r, a, b, c, d =>
    decide (r < L) && trial (r-1) t a b && trial (r+1) t c d
  | .fork w p M i skip take, r, a, b, c, d =>
    decide (r < L) && w.accept a b && w.accept c d &&
      (walk L skip r a b c d ||
       walk L take (liftRoot r M p i 1) (a*(p-1)) (b*p) c d ||
       walk L take (liftRoot r M p i (p-1)) a b (c*(p-1)) (d*p))

def hit (L : Nat) (ps : List Nat) : Bool :=
  walk L (build L (tables L ps) 4 1) 0 2 1 2 1

end MarkerSearch
