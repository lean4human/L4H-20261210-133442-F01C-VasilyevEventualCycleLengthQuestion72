import Q281L.Basic

/-!
# Q281 round 5: the template-cover certificate (definitions, evaluated by the kernel)

A template is `(y, x, P, ρ)`: `P` is the walk from `y` along the `m` steps coded by the bits of `w` (bit `i` set
iff step `i` is U), ending at `x`; `ρ` is the largest `i` with `U^i(x) ≤ y·2^K0`.  A piece adds `j`, the Y-gap
`(α, β] = (al/2^GRID, be/2^GRID]` and the R-interval `[lo, hi) = [lo/2^PREC, hi/2^PREC)`.
See `../../DESIGN.md` §3 for the meaning of the checks.  All checks are Boolean and are evaluated by
`decide +kernel` in the data modules; soundness is proved in `Q281L.CertSound`.
-/

namespace Q281L

open Q281Gaps

def K0 : Nat := 100
def EPS : Nat := 45
def GRID : Nat := 116
def PREC : Nat := 280

structure Tmpl where
  y : Nat
  x : Nat
  m : Nat
  w : Nat
  rho : Nat
deriving Repr

structure Piece where
  t : Tmpl
  j : Nat
  al : Nat
  be : Nat
  lo : Nat
  hi : Nat
deriving Repr

/-- the step word of a template path -/
def pword (m w : Nat) : List Bool := (List.range m).map (fun i => w.testBit i)

/-- `U^n x` -/
def iterU : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iterU n (U x)

/-- the shallow ray `U x, ..., U^ρ x` -/
def rayV : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => U x :: rayV n (U x)

/-- duplicate-free test with a bit mask: no vertex has its bit already set in `acc` -/
def nodupM : List Nat → Nat → Bool
  | [], _ => true
  | v :: vs, acc => Nat.beq ((acc >>> v) % 2) 0 && nodupM vs (acc ||| (1 <<< v))

/-- the bit mask of a list of vertices -/
def maskOf : List Nat → Nat
  | [] => 0
  | v :: vs => maskOf vs ||| (1 <<< v)

/-- the depth candidate of `v` above `y`: `log₂ ⌊(v-1)/(y-1)⌋` -/
def depthOf (y v : Nat) : Nat := Nat.log2 ((v - 1) / (y - 1))

/-- the window of `v` misses the Y-gap `(al, be]` (scaled by `2^GRID`) -/
def winOK (y al be v : Nat) : Bool :=
  let k := depthOf y v
  if (y - 1) * 2 ^ k < v && v ≤ y * 2 ^ k then
    k ≤ GRID && (v * 2 ^ (GRID - k) ≤ al || be ≤ (v - 1) * 2 ^ (GRID - k))
  else true

/-- template checks: `y ≥ 2`, the path ends at `x`, its vertices are `< 2^14` and pairwise distinct, `ρ` is
right, and no shallow ray vertex is a path vertex -/
def tmplOK (t : Tmpl) : Bool :=
  let P := verts (pword t.m t.w) t.y
  let u := iterU t.rho t.x
  2 ≤ t.y && walk (pword t.m t.w) t.y == t.x && P.all (fun p => p < 2 ^ 14) && nodupM P 0
    && u ≤ t.y * 2 ^ K0 && t.y * 2 ^ K0 < U u
    && (rayV t.rho t.x).all (fun r => 2 ^ 14 ≤ r || Nat.beq ((maskOf P >>> r) % 2) 0)

/-- piece checks: the Y-gap lies in `(y-1, y]`, every window of a path or shallow-ray vertex other than `y` misses
it, and the R-interval lies in `[Ghi·c/β, Glo·c/α)` -/
def pieceOK (pc : Piece) : Bool :=
  let t := pc.t
  let P := verts (pword t.m t.w) t.y
  let u := iterU t.rho t.x
  let aP := ups (pword t.m t.w)
  let E3 := 3 ^ (pc.j + aP + t.rho)
  let S := 2 ^ (PREC + t.m + t.rho + GRID)
  tmplOK t && (t.y - 1) * 2 ^ GRID ≤ pc.al && pc.al < pc.be && pc.be ≤ t.y * 2 ^ GRID
    && (P.all (fun v => v == t.y || winOK t.y pc.al pc.be v))
    && ((rayV t.rho t.x).all (fun v => winOK t.y pc.al pc.be v))
    && S * (u * (2 ^ EPS + 1) + 2 ^ (EPS + 1)) ≤ pc.lo * 2 ^ EPS * E3 * pc.be
    && pc.hi * E3 * pc.al ≤ S * u
    && pc.lo < pc.hi

/-- the chain covers `[1, 3)`: consecutive pieces overlap -/
def chainFrom : Nat → List Piece → Bool
  | c, [] => 3 * 2 ^ PREC ≤ c
  | c, pc :: rest => pc.lo ≤ c && chainFrom (max c pc.hi) rest

def chainOK (cs : List Piece) : Bool := chainFrom (2 ^ PREC) cs

end Q281L
