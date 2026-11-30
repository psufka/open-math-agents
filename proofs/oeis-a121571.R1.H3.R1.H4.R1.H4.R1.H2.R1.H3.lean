import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Eval

section
namespace FourthPaged

abbrev W : Nat := 262144

def shiftRuntime (x k : Nat) : Nat := x <<< k

@[simp] theorem shiftRuntime_eq (x k : Nat) : shiftRuntime x k = x <<< k := rfl

def modulus : Nat := shiftRuntime 1 W

def fullWord : Nat := modulus-1

inductive Chunk where | zero | full | data (v : Nat)

def value : Chunk → Nat | .zero => 0 | .full => fullWord | .data v => v

def store (v : Nat) := if v=0 then Chunk.zero else if v.log2+1=W ∧ v=fullWord then .full else .data v

def clip (v : Nat) := if v.log2<W then v else v%modulus

def mix (dst lo hi : Chunk) (r : Nat) : Chunk :=
  match dst,lo,hi with
  | .full,_,_ => .full
  | x,.zero,.zero => x
  | _,.full,.full => .full
  | x,a,b => store (clip (value x ||| (value a <<< r) ||| (value b >>> (W-r))))

abbrev Row := List Chunk

def item (xs : Row) (i : Nat) : Chunk := xs[i]?.getD .zero

def scan (r : Nat) (prev : Chunk) : Row → Row → Row
  | [], _ => []
  | x::xs, ys =>
    let y := ys.head?.getD .zero
    mix x y prev r :: scan r y xs ys.tail

def align : Nat → Nat → Row → Row → Row
  | 0, r, xs, ys => scan r .zero xs ys
  | _+1, _, [], _ => []
  | d+1, r, x::xs, ys => x :: align d r xs ys

abbrev PGTable := List Row

def blank (n : Nat) : Row := List.replicate n .zero

def start (n : Nat) : Row := (List.range n).map fun i => if i=0 then .data 1 else .zero

def fetch (n : Nat) (pg : PGTable) (k : Nat) : Row := pg[k]?.getD (blank n)

def upCell (n w : Nat) (pg : PGTable) : Nat → Row
  | 0 => fetch n pg 0
  | k+1 => align (w/W) (w%W) (fetch n pg (k+1)) (fetch n pg k)

def up (n C w : Nat) (pg : PGTable) : PGTable := (List.range (C+1)).map (upCell n w pg)

def levels (n C : Nat) : List Nat → PGTable
  | [] => [start n]
  | w::ws => up n C w (levels n C ws)

def merged (n : Nat) (pg : PGTable) (r : Nat) : List (Nat×Nat) → Row
  | [] => blank n
  | (k,e)::xs =>
    let dst := merged n pg r xs
    if (k+e)%240=r then align (((k+e)/240)/W) (((k+e)/240)%W) dst (fetch n pg k) else dst

def pageCount (bound : Nat) := bound/240/W+1

end FourthPaged

namespace FourthNative
open FourthPaged

def primeList : List Nat := [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761]

def weights := primeList.reverse.map (fun p => p^4/240)

def choices : List (Nat × Nat) := (List.range 76).flatMap fun k => [0,16,81,97,625,641,706,722].map (fun e => (k,e))

def sumN (n : Nat) (f : Nat → Nat) : Nat := ((List.range n).map f).sum

def countBits (n x : Nat) : Nat :=
  let m := ((1 <<< (32*n))-1)/4294967295
  sumN 32 (fun i => ((x >>> i) &&& m) % 4294967295)

def missing (v l : Nat) := (v % (1 <<< l)) ^^^ ((1 <<< l)-1)

def countChunk (c : Chunk) (l : Nat) :=
  match c with
  | .zero => l
  | .full => 0
  | .data x => countBits ((l+31)/32) (missing x l)

def tally : Row → Nat → Nat
  | [], _ => 0
  | x::xs, l => if l=0 then 0 else countChunk x (min l W) + tally xs (l-W)

def evaluate (b c : Nat) (ws : List Nat) (opts : List (Nat×Nat)) : Nat :=
  let n := pageCount b
  let pg := levels n c ws
  sumN 240 (fun r => tally (merged n pg r opts) ((b-r)/240+1))

end FourthNative
end

section
namespace FourthPaged

universe u

def forceNat {β : Type u} (x : Nat) (cont : Nat → β) : β :=
  match x with | 0 => cont 0 | n+1 => cont (n+1)

def forceChunk {β : Type u} (x : Chunk) (cont : Chunk → β) : β :=
  match x with
  | .zero => cont .zero
  | .full => cont .full
  | .data n => forceNat n (fun v => cont (.data v))

def forceRowAux {β : Type u} : Row → Row → (Row → β) → β
  | [], acc, cont => cont acc.reverse
  | x::xs, acc, cont => forceChunk x (fun y => forceRowAux xs (y::acc) cont)

def forceRow {β : Type u} (xs : Row) (cont : Row → β) := forceRowAux xs [] cont

def forceTableAux {β : Type u} : PGTable → PGTable → (PGTable → β) → β
  | [], acc, cont => cont acc.reverse
  | x::xs, acc, cont => forceRow x (fun y => forceTableAux xs (y::acc) cont)

def strictLevels {β : Type u} (n C : Nat) : List Nat → (PGTable → β) → β
  | [], cont => forceTableAux [start n] [] cont
  | w::ws, cont => strictLevels n C ws (fun old => forceTableAux (up n C w old) [] cont)

def strictSum (f : Nat → Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | x::xs, acc => forceNat (acc+f x) (fun value => strictSum f xs value)

def strictPaged (bound C : Nat) (ws : List Nat) (options : List (Nat×Nat)) : Nat :=
  let n := pageCount bound
  strictLevels n C ws (fun pg => strictSum (fun r =>
    forceRow (merged n pg r options) (fun row => FourthNative.tally row ((bound-r)/240+1))) (List.range 240) 0)

end FourthPaged
end

section
namespace FourthWindow

structure Window where
  offset : Nat
  bits : Nat

def empty : Window := ⟨0,0⟩
def expanded (x : Window) := x.bits <<< x.offset

def trim (x n : Nat) : Nat := if x >>> n = 0 then x else x % (1 <<< n)

def crop (x : Window) (hi : Nat) : Window := ⟨x.offset, trim x.bits (hi-x.offset)⟩

def shift (x : Window) (w : Nat) : Window := ⟨x.offset+w,x.bits⟩

def union (x y : Window) : Window :=
  if x.bits=0 then y else if y.bits=0 then x else
  let lo := min x.offset y.offset
  ⟨lo,(x.bits <<< (x.offset-lo)) ||| (y.bits <<< (y.offset-lo))⟩

def row (xs : List Window) (k : Nat) := xs[k]?.getD empty
def limit (xs : List Nat) (k : Nat) := xs[k]?.getD 0

def before (C w : Nat) (after : List Nat) :=
  (List.range (C+1)).map fun k => max (limit after k) (limit after (k+1)-w)

def next (w : Nat) (old : List Window) (after : List Nat) : Nat → Window
  | 0 => crop (row old 0) (limit after 0)
  | k+1 =>
    let hi := limit after (k+1)
    union (crop (row old (k+1)) hi) (crop (shift (row old k) w) hi)

def run (C : Nat) : List Nat → List Nat → List Window
  | [], _ => [⟨0,1⟩]
  | w::ws, after =>
    let old := run C ws (before C w after)
    (List.range (C+1)).map (next w old after)

def need (n k : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (j,z)::xs => if j=k then max (n-z) (need n k xs) else need n k xs

def needs (n C : Nat) (opts : List (Nat × Nat)) := (List.range (C+1)).map fun k => need n k opts

def merged (pg : List Window) : List (Nat × Nat) → Window
  | [] => empty
  | (k,z)::xs => union (shift (row pg k) z) (merged pg xs)

def missingCount (w : Window) (n : Nat) :=
  let l := n-w.offset
  min n w.offset + FourthNative.countBits ((l+31)/32) (FourthNative.missing w.bits l)

def count (n C : Nat) (ws : List Nat) (opts : List (Nat × Nat)) :=
  let pg := run C ws (needs n C opts)
  missingCount (merged pg opts) n

def forceNats {β : Type} : List Nat → List Nat → (List Nat → β) → β
  | [], acc, cont => cont acc.reverse
  | x::xs, acc, cont => FourthPaged.forceNat x (fun v => forceNats xs (v::acc) cont)

def forceWindows {β : Type} : List Window → List Window → (List Window → β) → β
  | [], acc, cont => cont acc.reverse
  | x::xs, acc, cont => FourthPaged.forceNat x.offset (fun lo => FourthPaged.forceNat x.bits
      (fun bits => forceWindows xs (⟨lo,bits⟩::acc) cont))

def strictRun {β : Type} (C : Nat) : List Nat → List Nat → (List Window → β) → β
  | [], _, cont => cont [⟨0,1⟩]
  | w::ws, after, cont =>
    forceNats (before C w after) [] (fun prev => strictRun C ws prev (fun old =>
      forceWindows ((List.range (C+1)).map (next w old after)) [] cont))

def strictCount (n C : Nat) (ws : List Nat) (opts : List (Nat × Nat)) :=
  forceNats (needs n C opts) [] (fun after => strictRun C ws after
    (fun pg => forceWindows [merged pg opts] [] (fun xs => missingCount (row xs 0) n)))

def picks (r : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (k,e)::xs =>
    if (k+e)%240 = r then (k,(k+e)/240)::picks r xs else picks r xs

def lower (infty : Nat) (xs : List Nat) (k : Nat) := xs[k]?.getD infty

def lowerNext (infty C w : Nat) (xs : List Nat) := (List.range (C+1)).map fun k =>
  match k with
  | 0 => lower infty xs 0
  | i+1 => min (lower infty xs (i+1)) (lower infty xs i + w)

def lowers (infty C : Nat) : List Nat → List Nat
  | [] => [0]
  | w::ws => lowerNext infty C w (lowers infty C ws)

end FourthWindow
end

section
namespace FourthWinFast
open FourthWindow

def crop {β : Type} (w : Window) (n : Nat) (ret : Window → β) : β :=
  match w with
  | ⟨lo,x⟩ =>
    if n ≤ lo then ret ⟨lo,0⟩ else
    let width := n-lo
    if x >>> width = 0 then ret ⟨lo,x⟩ else
    FourthPaged.forceNat (x &&& ((1 <<< width)-1)) (fun v => ret ⟨lo,v⟩)

def unite {β : Type} (a b : Window) (ret : Window → β) : β :=
  match a,b with
  | ⟨s,x⟩,⟨t,y⟩ =>
    if x=0 then ret ⟨t,y⟩ else if y=0 then ret ⟨s,x⟩ else
    if s ≤ t then FourthPaged.forceNat (x ||| (y <<< (t-s))) (fun z => ret ⟨s,z⟩)
    else FourthPaged.forceNat ((x <<< (s-t)) ||| y) (fun z => ret ⟨t,z⟩)

def cell {β : Type} (w : Nat) (old : List Window) (after : List Nat) : Nat → (Window → β) → β
  | 0, ret => crop (row old 0) (limit after 0) ret
  | k+1, ret =>
    let hi := limit after (k+1)
    crop (row old (k+1)) hi (fun x => crop (shift (row old k) w) hi (fun y => unite x y ret))

def build {β : Type} (w : Nat) (old : List Window) (after : List Nat) : List Nat → List Window → (List Window → β) → β
  | [], acc, ret => ret acc.reverse
  | i::is, acc, ret => cell w old after i (fun a => build w old after is (a::acc) ret)

def table {β : Type} (C : Nat) : List Nat → List Nat → (List Window → β) → β
  | [], _, ret => ret [⟨0,1⟩]
  | w::ws, after, ret => forceNats (before C w after) [] (fun prev => table C ws prev (fun old => build w old after (List.range (C+1)) [] ret))

def pop (len x : Nat) :=
  FourthPaged.forceNat (FourthNative.missing x len) (fun holes =>
    FourthPaged.forceNat (((1 <<< (32*((len+31)/32)))-1)/4294967295) (fun mask =>
      FourthPaged.strictSum (fun i => ((holes >>> i) &&& mask) % 4294967295) (List.range 32) 0))

def count (n C : Nat) (ws : List Nat) (opts : List (Nat × Nat)) :=
  forceNats (needs n C opts) [] (fun after => table C ws after (fun pg =>
    forceWindows [merged pg opts] [] (fun xs =>
      let a := row xs 0
      min n a.offset + pop (n-a.offset) a.bits)))

end FourthWinFast
end

section
namespace FourthWindowCheckpoint
open FourthWindow

abbrev Saved := List (Nat × Nat)
def pack (rows : List Window) : Saved := rows.map fun a => (a.offset,a.bits)
def unpack (rows : Saved) : List Window := rows.map fun a => ⟨a.1,a.2⟩
def seed : Saved := [(0,1)]

def fronts (c : Nat) : List Nat → List Nat → List Nat
  | [], after => after
  | w::ws, after => fronts c ws (before c w after)

def runFrom (c : Nat) (old : List Window) : List Nat → List Nat → List Window
  | [], _ => old
  | w::ws, after => (List.range (c+1)).map (next w (runFrom c old ws (before c w after)) after)

def strictFrom {β : Type} (c : Nat) (old : List Window) : List Nat → List Nat → (List Window → β) → β
  | [], _, ret => ret old
  | w::ws, after, ret => forceNats (before c w after) [] (fun pre => strictFrom c old ws pre (fun tbl =>
      FourthWinFast.build w tbl after (List.range (c+1)) [] ret))

def advance (c : Nat) (old : Saved) (ws after : List Nat) : Saved :=
  strictFrom c (unpack old) ws after pack

def finish (n : Nat) (s : Saved) (opts : List (Nat × Nat)) : Nat :=
  FourthWindow.forceWindows [merged (unpack s) opts] [] (fun out =>
    let a := row out 0
    min n a.offset + FourthWinFast.pop (n-a.offset) a.bits)

end FourthWindowCheckpoint
end

section
namespace FourthWindowWitness
open FourthWindowCheckpoint

abbrev Segment := List Nat × List Nat

inductive Chain (c : Nat) : Saved → List Segment → Saved → Prop
  | nil (s) : Chain c s [] s
  | step {a b z : Saved} {w h : List Nat} {tail : List Segment} :
    advance c a w h = b → Chain c b tail z → Chain c a ((w,h)::tail) z

abbrev Accepted (n c : Nat) (opts : List (Nat × Nat)) (blocks : List Segment) (ans : Nat) : Prop :=
  ∃ s, Chain c seed blocks s ∧ finish n s opts = ans

theorem extend {c : Nat} {a x y : Saved} {ss : List Segment} {w h : List Nat}
    (path : Chain c a ss x) (edge : advance c x w h=y) : Chain c a (ss++[(w,h)]) y := by
  induction path with
  | nil s => exact Chain.step edge (Chain.nil _)
  | step first rest ih => exact Chain.step first (ih edge)

end FourthWindowWitness
end

section
namespace FourthStreamed.Win071Fine
open FourthWindowWitness FourthWindowCheckpoint
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev inputs : List Nat := [373025107, 356925699, 311742141, 307000902, 279679019, 266723142, 258339575, 242166869, 234371394, 219346552, 198178383, 191475284, 188188231, 181741270, 169345680, 160473625, 154755766, 146467188, 143779788, 130893217, 128423603, 116595554, 107737340, 103502487, 95408521, 89656928, 85969737, 80653661, 75588028, 69209634, 64697512, 61814515, 60409697, 53741324, 50015053, 42075163, 39991354, 38978966, 37011975, 30708545, 26726033, 25978498, 24530581, 22473252, 21817143, 19934794, 18176960, 16538025, 14055844, 13595036, 12280398, 11458577, 11063491, 10304056, 8258831, 6534330, 6275577, 5781200, 5545264, 4472013, 4277607, 3732271, 3240818, 2941299, 2531555, 2166190, 2053685, 1555421, 1467814, 1227083, 1083936, 679364, 588159, 546165, 468962, 433585, 368872, 261426, 197743, 162292, 118326, 105882, 83963, 57691, 50489, 32877, 20332, 14245, 11774, 7809, 3848, 2947, 1166, 543, 348, 119, 61, 10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev options : List (Nat × Nat) := [(55, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev initial : List Nat := [149357294, 171830546, 193647689, 213582483, 231759443, 248297468, 262353312, 275948348, 288228746, 299687323, 310750814, 321054870, 329313701, 335848031, 342123608, 347904808, 353450072, 357922085, 362199692, 365931963, 369172781, 372114080, 374645635, 376811825, 378865510, 380420931, 381888745, 383115828, 384199764, 384879128, 385467287, 386013452, 386482414, 386915999, 387284871, 387546297, 387744040, 387906332, 388024658, 388130540, 388214503, 388272194, 388322683, 388355560, 388375892, 388390137, 388401911, 388409720, 388413568, 388416515, 388417681, 388418224, 388418572, 388418691, 388418752, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev n : Nat := 388418762
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev c : Nat := 55
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w1 : List Nat := [348, 119, 61, 10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h1 : List Nat := [41414175, 72122720, 98848753, 124827251, 149357832, 171831084, 193648227, 213583021, 231759981, 248298006, 262353850, 275948886, 288229284, 299687861, 310751352, 321055408, 329314239, 335848569, 342124146, 347905346, 353450610, 357922623, 362200230, 365932501, 369173319, 372114618, 374646173, 376812363, 378866048, 380421469, 381889283, 383116366, 384200302, 384879666, 385467825, 386013990, 386482952, 386916537, 387285409, 387546835, 387744578, 387906870, 388025196, 388131078, 388215041, 388272732, 388323221, 388356098, 388376430, 388390675, 388402449, 388410258, 388414106, 388417053, 388418219, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w2 : List Nat := [3848, 2947, 1166, 543]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h2 : List Nat := [0, 0, 0, 4410704, 41422679, 72131224, 98857257, 124835755, 149366336, 171839588, 193656731, 213591525, 231768485, 248306510, 262362354, 275957390, 288237788, 299696365, 310759856, 321063912, 329322743, 335857073, 342132650, 347913850, 353459114, 357931127, 362208734, 365941005, 369181823, 372123122, 374654677, 376820867, 378874552, 380429973, 381897787, 383124870, 384208806, 384888170, 385476329, 386022494, 386491456, 386925041, 387293913, 387555339, 387753082, 387915374, 388033700, 388139582, 388223545, 388281236, 388331725, 388364602, 388384934, 388399179, 388410953, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w3 : List Nat := [20332, 14245, 11774, 7809]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h3 : List Nat := [0, 0, 0, 0, 0, 0, 0, 4464864, 41476839, 72185384, 98911417, 124889915, 149420496, 171893748, 193710891, 213645685, 231822645, 248360670, 262416514, 276011550, 288291948, 299750525, 310814016, 321118072, 329376903, 335911233, 342186810, 347968010, 353513274, 357985287, 362262894, 365995165, 369235983, 372177282, 374708837, 376875027, 378928712, 380484133, 381951947, 383179030, 384262966, 384942330, 385530489, 386076654, 386545616, 386979201, 387348073, 387609499, 387807242, 387969534, 388087860, 388193742, 388277705, 388335396, 388385885, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w4 : List Nat := [83963, 57691, 50489, 32877]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h4 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4689884, 41701859, 72410404, 99136437, 125114935, 149645516, 172118768, 193935911, 213870705, 232047665, 248585690, 262641534, 276236570, 288516968, 299975545, 311039036, 321343092, 329601923, 336136253, 342411830, 348193030, 353738294, 358210307, 362487914, 366220185, 369461003, 372402302, 374933857, 377100047, 379153732, 380709153, 382176967, 383404050, 384487986, 385167350, 385755509, 386301674, 386770636, 387204221, 387573093, 387834519, 388032262, 388194554, 388312880, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w5 : List Nat := [197743, 162292, 118326, 105882]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h5 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5274127, 42286102, 72994647, 99720680, 125699178, 150229759, 172703011, 194520154, 214454948, 232631908, 249169933, 263225777, 276820813, 289101211, 300559788, 311623279, 321927335, 330186166, 336720496, 342996073, 348777273, 354322537, 358794550, 363072157, 366804428, 370045246, 372986545, 375518100, 377684290, 379737975, 381293396, 382761210, 383988293, 385072229, 385751593, 386339752, 386885917, 387354879, 387788464, 388157336, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w6 : List Nat := [468962, 433585, 368872, 261426]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h6 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6806972, 43818947, 74527492, 101253525, 127232023, 151762604, 174235856, 196052999, 215987793, 234164753, 250702778, 264758622, 278353658, 290634056, 302092633, 313156124, 323460180, 331719011, 338253341, 344528918, 350310118, 355855382, 360327395, 364605002, 368337273, 371578091, 374519390, 377050945, 379217135, 381270820, 382826241, 384294055, 385521138, 386605074, 387284438, 387872597, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w7 : List Nat := [1083936, 679364, 588159, 546165]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h7 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9704596, 46716571, 77425116, 104151149, 130129647, 154660228, 177133480, 198950623, 218885417, 237062377, 253600402, 267656246, 281251282, 293531680, 304990257, 316053748, 326357804, 334616635, 341150965, 347426542, 353207742, 358753006, 363225019, 367502626, 371234897, 374475715, 377417014, 379948569, 382114759, 384168444, 385723865, 387191679, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w8 : List Nat := [2053685, 1555421, 1467814, 1227083]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h8 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16008599, 53020574, 83729119, 110455152, 136433650, 160964231, 183437483, 205254626, 225189420, 243366380, 259904405, 273960249, 287555285, 299835683, 311294260, 322357751, 332661807, 340920638, 347454968, 353730545, 359511745, 365057009, 369529022, 373806629, 377538900, 380779718, 383721017, 386252572, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w9 : List Nat := [3240818, 2941299, 2531555, 2166190]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h9 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26888461, 63900436, 94608981, 121335014, 147313512, 171844093, 194317345, 216134488, 236069282, 254246242, 270784267, 284840111, 298435147, 310715545, 322174122, 333237613, 343541669, 351800500, 358334830, 364610407, 370391607, 375936871, 380408884, 384686491, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w10 : List Nat := [5545264, 4472013, 4277607, 3732271]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h10 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5936650, 44915616, 81927591, 112636136, 139362169, 165340667, 189871248, 212344500, 234161643, 254096437, 272273397, 288811422, 302867266, 316462302, 328742700, 340201277, 351264768, 361568824, 369827655, 376361985, 382637562, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w11 : List Nat := [8258831, 6534330, 6275577, 5781200]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h11 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32786588, 71765554, 108777529, 139486074, 166212107, 192190605, 216721186, 239194438, 261011581, 280946375, 299123335, 315661360, 329717204, 343312240, 355592638, 367051215, 378114706, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w12 : List Nat := [12280398, 11458577, 11063491, 10304056]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h12 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37901756, 77893110, 116872076, 153884051, 184592596, 211318629, 237297127, 261827708, 284300960, 306118103, 326052897, 344229857, 360767882, 374823726, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w13 : List Nat := [13595036]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h13 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9421629, 51496792, 91488146, 130467112, 167479087, 198187632, 224913665, 250892163, 275422744, 297895996, 319713139, 339647933, 357824893, 374362918, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w14 : List Nat := [14055844]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h14 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23477473, 65552636, 105543990, 144522956, 181534931, 212243476, 238969509, 264948007, 289478588, 311951840, 333768983, 353703777, 371880737, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w15 : List Nat := [16538025]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h15 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40015498, 82090661, 122082015, 161060981, 198072956, 228781501, 255507534, 281486032, 306016613, 328489865, 350307008, 370241802, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w16 : List Nat := [18176960]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h16 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8177405, 58192458, 100267621, 140258975, 179237941, 216249916, 246958461, 273684494, 299662992, 324193573, 346666825, 368483968, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w17 : List Nat := [19934794]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h17 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28112199, 78127252, 120202415, 160193769, 199172735, 236184710, 266893255, 293619288, 319597786, 344128367, 366601619, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w18 : List Nat := [21817143]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h18 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 49929342, 99944395, 142019558, 182010912, 220989878, 258001853, 288710398, 315436431, 341414929, 365945510, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w19 : List Nat := [22473252]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h19 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18661270, 72402594, 122417647, 164492810, 204484164, 243463130, 280475105, 311183650, 337909683, 363888181, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w20 : List Nat := [24530581]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h20 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43191851, 96933175, 146948228, 189023391, 229014745, 267993711, 305005686, 335714231, 362440264, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w21 : List Nat := [25978498]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h21 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8760652, 69170349, 122911673, 172926726, 215001889, 254993243, 293972209, 330984184, 361692729, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w22 : List Nat := [26726033]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h22 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35486685, 95896382, 149637706, 199652759, 241727922, 281719276, 320698242, 357710217, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w23 : List Nat := [30708545]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h23 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4380715, 66195230, 126604927, 180346251, 230361304, 272436467, 312427821, 351406787, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w24 : List Nat := [37011975]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h24 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41392690, 103207205, 163616902, 217358226, 267373279, 309448442, 349439796, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w25 : List Nat := [38978966]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h25 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15674144, 80371656, 142186171, 202595868, 256337192, 306352245, 348427408, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w26 : List Nat := [39991354]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h26 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55665498, 120363010, 182177525, 242587222, 296328546, 346343599, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w27 : List Nat := [42075163]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h27 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28531027, 97740661, 162438173, 224252688, 284662385, 338403709, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w28 : List Nat := [50015053]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h28 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2958052, 78546080, 147755714, 212453226, 274267741, 334677438, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w29 : List Nat := [53741324]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h29 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 56699376, 132287404, 201497038, 266194550, 328009065, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w30 : List Nat := [60409697]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h30 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36455412, 117109073, 192697101, 261906735, 326604247, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w31 : List Nat := [61814515]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h31 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12300190, 98269927, 178923588, 254511616, 323721250, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w32 : List Nat := [64697512]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h32 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76997702, 162967439, 243621100, 319209128, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w33 : List Nat := [69209634]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h33 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 56550408, 146207336, 232177073, 312830734, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w34 : List Nat := [75588028]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h34 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36729915, 132138436, 221795364, 307765101, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w35 : List Nat := [80653661]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h35 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13881089, 117383576, 212792097, 302449025, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w36 : List Nat := [85969737]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h36 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 99850826, 203353313, 298761834, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w37 : List Nat := [89656928]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h37 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 81770414, 189507754, 293010241, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w38 : List Nat := [95408521]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h38 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60583381, 177178935, 284916275, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w39 : List Nat := [103502487]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h39 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35662265, 164085868, 280681422, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w40 : List Nat := [107737340]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h40 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12506388, 143399605, 271823208, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w41 : List Nat := [116595554]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h41 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 129101942, 259995159, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w42 : List Nat := [128423603]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h42 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 113745757, 257525545, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w43 : List Nat := [130893217]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h43 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 98171786, 244638974, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w44 : List Nat := [143779788]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h44 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 87195808, 241951574, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w45 : List Nat := [146467188]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h45 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 73189371, 233662996, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w46 : List Nat := [154755766]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h46 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 58599457, 227945137, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w47 : List Nat := [160473625]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h47 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37331812, 219073082, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w48 : List Nat := [169345680]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h48 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18489261, 206677492, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w49 : List Nat := [181741270]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h49 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8755247, 200230531, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w50 : List Nat := [188188231]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h50 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 196943478, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w51 : List Nat := [191475284]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h51 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 190240379, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w52 : List Nat := [198178383]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h52 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 169072210, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w53 : List Nat := [219346552]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h53 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 154047368, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w54 : List Nat := [234371394]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h54 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 146251893, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w55 : List Nat := [242166869]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h55 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 130079187, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w56 : List Nat := [258339575]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h56 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 121695620, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w57 : List Nat := [307000902, 279679019, 266723142]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h57 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76676621, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev w58 : List Nat := [373025107, 356925699, 311742141]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev h58 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 388418762]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev steps : List Segment := [(w1,h1), (w2,h2), (w3,h3), (w4,h4), (w5,h5), (w6,h6), (w7,h7), (w8,h8), (w9,h9), (w10,h10), (w11,h11), (w12,h12), (w13,h13), (w14,h14), (w15,h15), (w16,h16), (w17,h17), (w18,h18), (w19,h19), (w20,h20), (w21,h21), (w22,h22), (w23,h23), (w24,h24), (w25,h25), (w26,h26), (w27,h27), (w28,h28), (w29,h29), (w30,h30), (w31,h31), (w32,h32), (w33,h33), (w34,h34), (w35,h35), (w36,h36), (w37,h37), (w38,h38), (w39,h39), (w40,h40), (w41,h41), (w42,h42), (w43,h43), (w44,h44), (w45,h45), (w46,h46), (w47,h47), (w48,h48), (w49,h49), (w50,h50), (w51,h51), (w52,h52), (w53,h53), (w54,h54), (w55,h55), (w56,h56), (w57,h57), (w58,h58)]
end FourthStreamed.Win071Fine
end

section
namespace FourthStreamed.Win071Fine.S000
open FourthWindowWitness FourthWindowCheckpoint
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
abbrev state : Saved := seed
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 0) state := Chain.nil _
end FourthStreamed.Win071Fine.S000
end

section
namespace FourthExchange.Numeric
open FourthWindow FourthWindowCheckpoint FourthWindowWitness

abbrev reverseSaved (c : Nat) (s : Saved) : Saved :=
  (List.range (c+1)).map (fun j => s[c-j]?.getD (0,0))

abbrev finishMixed (small bigSwaps baseline n : Nat) (lo hi : Saved) :=
  let final := union (row (unpack lo) small) (shift (row (unpack hi) bigSwaps) baseline)
  let width := n-final.offset
  min n final.offset + FourthWinFast.pop width final.bits

abbrev Accepted (small bigSwaps baseline n ans : Nat)
    (addHigh omitLow normal : List Segment) : Prop :=
  ∃ hi down lo, Chain bigSwaps seed addHigh hi ∧
    Chain bigSwaps (reverseSaved bigSwaps hi) omitLow down ∧
    Chain small seed normal lo ∧ finishMixed small bigSwaps baseline n lo down=ans

end FourthExchange.Numeric
end

section
namespace FourthCellCheck
open FourthWindow FourthWindowCheckpoint

abbrev Datum := Nat × Nat
def encode (x : Window) : Datum := (x.offset,x.bits)
def decode (x : Datum) : Window := ⟨x.1,x.2⟩
def get (s : Saved) (k : Nat) : Datum := s[k]?.getD (0,0)

def update (w hi : Nat) (dst src : Datum) : Nat → Datum
  | 0 => FourthWinFast.crop (decode dst) hi encode
  | _+1 => FourthWinFast.crop (decode dst) hi (fun x => FourthWinFast.crop (shift (decode src) w) hi
      (fun y => FourthWinFast.unite x y encode))

def values (c w : Nat) (after : List Nat) (old : Saved) := (List.range (c+1)).map fun k =>
  update w (limit after k) (get old k) (get old (k-1)) k

end FourthCellCheck
end

section
namespace FourthExchange.Detached
open FourthWindowWitness FourthWindowCheckpoint

def proposed (card : Nat) (start : Saved) (steps : List Segment) (n : Nat) : Saved :=
  (steps.take n).foldl (fun acc segment => advance card acc segment.1 segment.2) start

end FourthExchange.Detached
end

section
namespace FourthStreamed.Win071Fine.S001
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c seed (steps.drop 0) 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S000.state w1 h1=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 1) state := by
  have split : steps.take 1 = (steps.take 0)++[(w1,h1)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S000.trace valid
end FourthStreamed.Win071Fine.S001
end

section
namespace FourthStreamed.Win071Fine.S002
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c seed (steps.drop 0) 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S001.state w2 h2=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 2) state := by
  have split : steps.take 2 = (steps.take 1)++[(w2,h2)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S001.trace valid
end FourthStreamed.Win071Fine.S002
end

section
namespace FourthStreamed.Win071Fine.S003
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c seed (steps.drop 0) 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S002.state w3 h3=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 3) state := by
  have split : steps.take 3 = (steps.take 2)++[(w3,h3)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S002.trace valid
end FourthStreamed.Win071Fine.S003
end

section
namespace FourthStreamed.Win071Fine.S004
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def state : Saved := eval% FourthExchange.Detached.proposed c seed (steps.drop 0) 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S003.state w4 h4=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 4) state := by
  have split : steps.take 4 = (steps.take 3)++[(w4,h4)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S003.trace valid
end FourthStreamed.Win071Fine.S004
end

section
namespace FourthStreamed.Win071Fine.S005
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S004.state (steps.drop 4) 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S004.state w5 h5=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 5) state := by
  have split : steps.take 5 = (steps.take 4)++[(w5,h5)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S004.trace valid
end FourthStreamed.Win071Fine.S005
end

section
namespace FourthStreamed.Win071Fine.S006
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S004.state (steps.drop 4) 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S005.state w6 h6=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 6) state := by
  have split : steps.take 6 = (steps.take 5)++[(w6,h6)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S005.trace valid
end FourthStreamed.Win071Fine.S006
end

section
namespace FourthStreamed.Win071Fine.S007
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S004.state (steps.drop 4) 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S006.state w7 h7=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 7) state := by
  have split : steps.take 7 = (steps.take 6)++[(w7,h7)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S006.trace valid
end FourthStreamed.Win071Fine.S007
end

section
namespace FourthStreamed.Win071Fine.S008
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S004.state (steps.drop 4) 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S007.state w8 h8=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 8) state := by
  have split : steps.take 8 = (steps.take 7)++[(w8,h8)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S007.trace valid
end FourthStreamed.Win071Fine.S008
end

section
namespace FourthStreamed.Win071Fine.S009
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S008.state (steps.drop 8) 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S008.state w9 h9=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 9) state := by
  have split : steps.take 9 = (steps.take 8)++[(w9,h9)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S008.trace valid
end FourthStreamed.Win071Fine.S009
end

section
namespace FourthStreamed.Win071Fine.S010
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S008.state (steps.drop 8) 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S009.state w10 h10=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 10) state := by
  have split : steps.take 10 = (steps.take 9)++[(w10,h10)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S009.trace valid
end FourthStreamed.Win071Fine.S010
end

section
namespace FourthStreamed.Win071Fine.S011
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S008.state (steps.drop 8) 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S010.state w11 h11=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 11) state := by
  have split : steps.take 11 = (steps.take 10)++[(w11,h11)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S010.trace valid
end FourthStreamed.Win071Fine.S011
end

section
namespace FourthStreamed.Win071Fine.S012
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S008.state (steps.drop 8) 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S011.state w12 h12=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 12) state := by
  have split : steps.take 12 = (steps.take 11)++[(w12,h12)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S011.trace valid
end FourthStreamed.Win071Fine.S012
end

section
namespace FourthStreamed.Win071Fine.S013
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S012.state (steps.drop 12) 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S012.state w13 h13=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 13) state := by
  have split : steps.take 13 = (steps.take 12)++[(w13,h13)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S012.trace valid
end FourthStreamed.Win071Fine.S013
end

section
namespace FourthStreamed.Win071Fine.S014
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S012.state (steps.drop 12) 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S013.state w14 h14=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 14) state := by
  have split : steps.take 14 = (steps.take 13)++[(w14,h14)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S013.trace valid
end FourthStreamed.Win071Fine.S014
end

section
namespace FourthStreamed.Win071Fine.S015
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S012.state (steps.drop 12) 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S014.state w15 h15=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 15) state := by
  have split : steps.take 15 = (steps.take 14)++[(w15,h15)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S014.trace valid
end FourthStreamed.Win071Fine.S015
end

section
namespace FourthStreamed.Win071Fine.S016
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S012.state (steps.drop 12) 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S015.state w16 h16=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 16) state := by
  have split : steps.take 16 = (steps.take 15)++[(w16,h16)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S015.trace valid
end FourthStreamed.Win071Fine.S016
end

section
namespace FourthStreamed.Win071Fine.S017
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S016.state (steps.drop 16) 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S016.state w17 h17=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 17) state := by
  have split : steps.take 17 = (steps.take 16)++[(w17,h17)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S016.trace valid
end FourthStreamed.Win071Fine.S017
end

section
namespace FourthStreamed.Win071Fine.S018
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S016.state (steps.drop 16) 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S017.state w18 h18=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 18) state := by
  have split : steps.take 18 = (steps.take 17)++[(w18,h18)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S017.trace valid
end FourthStreamed.Win071Fine.S018
end

section
namespace FourthStreamed.Win071Fine.S019
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S016.state (steps.drop 16) 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S018.state w19 h19=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 19) state := by
  have split : steps.take 19 = (steps.take 18)++[(w19,h19)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S018.trace valid
end FourthStreamed.Win071Fine.S019
end

section
namespace FourthStreamed.Win071Fine.S020
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S016.state (steps.drop 16) 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S019.state w20 h20=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 20) state := by
  have split : steps.take 20 = (steps.take 19)++[(w20,h20)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S019.trace valid
end FourthStreamed.Win071Fine.S020
end

section
namespace FourthStreamed.Win071Fine.S021
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S020.state (steps.drop 20) 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S020.state w21 h21=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 21) state := by
  have split : steps.take 21 = (steps.take 20)++[(w21,h21)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S020.trace valid
end FourthStreamed.Win071Fine.S021
end

section
namespace FourthStreamed.Win071Fine.S022
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S020.state (steps.drop 20) 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S021.state w22 h22=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 22) state := by
  have split : steps.take 22 = (steps.take 21)++[(w22,h22)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S021.trace valid
end FourthStreamed.Win071Fine.S022
end

section
namespace FourthStreamed.Win071Fine.S023
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S020.state (steps.drop 20) 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S022.state w23 h23=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 23) state := by
  have split : steps.take 23 = (steps.take 22)++[(w23,h23)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S022.trace valid
end FourthStreamed.Win071Fine.S023
end

section
namespace FourthStreamed.Win071Fine.S024
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S020.state (steps.drop 20) 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S023.state w24 h24=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 24) state := by
  have split : steps.take 24 = (steps.take 23)++[(w24,h24)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S023.trace valid
end FourthStreamed.Win071Fine.S024
end

section
namespace FourthStreamed.Win071Fine.S025
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S024.state (steps.drop 24) 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S024.state w25 h25=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 25) state := by
  have split : steps.take 25 = (steps.take 24)++[(w25,h25)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S024.trace valid
end FourthStreamed.Win071Fine.S025
end

section
namespace FourthStreamed.Win071Fine.S026
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S024.state (steps.drop 24) 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S025.state w26 h26=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 26) state := by
  have split : steps.take 26 = (steps.take 25)++[(w26,h26)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S025.trace valid
end FourthStreamed.Win071Fine.S026
end

section
namespace FourthStreamed.Win071Fine.S027
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S024.state (steps.drop 24) 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S026.state w27 h27=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 27) state := by
  have split : steps.take 27 = (steps.take 26)++[(w27,h27)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S026.trace valid
end FourthStreamed.Win071Fine.S027
end

section
namespace FourthStreamed.Win071Fine.S028
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S024.state (steps.drop 24) 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S027.state w28 h28=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 28) state := by
  have split : steps.take 28 = (steps.take 27)++[(w28,h28)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S027.trace valid
end FourthStreamed.Win071Fine.S028
end

section
namespace FourthStreamed.Win071Fine.S029
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S028.state (steps.drop 28) 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S028.state w29 h29=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 29) state := by
  have split : steps.take 29 = (steps.take 28)++[(w29,h29)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S028.trace valid
end FourthStreamed.Win071Fine.S029
end

section
namespace FourthStreamed.Win071Fine.S030
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S028.state (steps.drop 28) 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S029.state w30 h30=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 30) state := by
  have split : steps.take 30 = (steps.take 29)++[(w30,h30)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S029.trace valid
end FourthStreamed.Win071Fine.S030
end

section
namespace FourthStreamed.Win071Fine.S031
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S028.state (steps.drop 28) 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S030.state w31 h31=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 31) state := by
  have split : steps.take 31 = (steps.take 30)++[(w31,h31)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S030.trace valid
end FourthStreamed.Win071Fine.S031
end

section
namespace FourthStreamed.Win071Fine.S032
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S028.state (steps.drop 28) 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S031.state w32 h32=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 32) state := by
  have split : steps.take 32 = (steps.take 31)++[(w32,h32)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S031.trace valid
end FourthStreamed.Win071Fine.S032
end

section
namespace FourthStreamed.Win071Fine.S033
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S032.state (steps.drop 32) 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S032.state w33 h33=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 33) state := by
  have split : steps.take 33 = (steps.take 32)++[(w33,h33)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S032.trace valid
end FourthStreamed.Win071Fine.S033
end

section
namespace FourthStreamed.Win071Fine.S034
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S032.state (steps.drop 32) 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S033.state w34 h34=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 34) state := by
  have split : steps.take 34 = (steps.take 33)++[(w34,h34)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S033.trace valid
end FourthStreamed.Win071Fine.S034
end

section
namespace FourthStreamed.Win071Fine.S035
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S032.state (steps.drop 32) 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S034.state w35 h35=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 35) state := by
  have split : steps.take 35 = (steps.take 34)++[(w35,h35)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S034.trace valid
end FourthStreamed.Win071Fine.S035
end

section
namespace FourthStreamed.Win071Fine.S036
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S032.state (steps.drop 32) 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S035.state w36 h36=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 36) state := by
  have split : steps.take 36 = (steps.take 35)++[(w36,h36)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S035.trace valid
end FourthStreamed.Win071Fine.S036
end

section
namespace FourthStreamed.Win071Fine.S037
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S036.state (steps.drop 36) 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S036.state w37 h37=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 37) state := by
  have split : steps.take 37 = (steps.take 36)++[(w37,h37)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S036.trace valid
end FourthStreamed.Win071Fine.S037
end

section
namespace FourthStreamed.Win071Fine.S038
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S036.state (steps.drop 36) 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S037.state w38 h38=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 38) state := by
  have split : steps.take 38 = (steps.take 37)++[(w38,h38)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S037.trace valid
end FourthStreamed.Win071Fine.S038
end

section
namespace FourthStreamed.Win071Fine.S039
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S036.state (steps.drop 36) 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S038.state w39 h39=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 39) state := by
  have split : steps.take 39 = (steps.take 38)++[(w39,h39)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S038.trace valid
end FourthStreamed.Win071Fine.S039
end

section
namespace FourthStreamed.Win071Fine.S040
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S036.state (steps.drop 36) 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S039.state w40 h40=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 40) state := by
  have split : steps.take 40 = (steps.take 39)++[(w40,h40)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S039.trace valid
end FourthStreamed.Win071Fine.S040
end

section
namespace FourthStreamed.Win071Fine.S041
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S040.state (steps.drop 40) 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S040.state w41 h41=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 41) state := by
  have split : steps.take 41 = (steps.take 40)++[(w41,h41)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S040.trace valid
end FourthStreamed.Win071Fine.S041
end

section
namespace FourthStreamed.Win071Fine.S042
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S040.state (steps.drop 40) 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S041.state w42 h42=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 42) state := by
  have split : steps.take 42 = (steps.take 41)++[(w42,h42)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S041.trace valid
end FourthStreamed.Win071Fine.S042
end

section
namespace FourthStreamed.Win071Fine.S043
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S040.state (steps.drop 40) 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S042.state w43 h43=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 43) state := by
  have split : steps.take 43 = (steps.take 42)++[(w43,h43)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S042.trace valid
end FourthStreamed.Win071Fine.S043
end

section
namespace FourthStreamed.Win071Fine.S044
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S040.state (steps.drop 40) 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S043.state w44 h44=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 44) state := by
  have split : steps.take 44 = (steps.take 43)++[(w44,h44)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S043.trace valid
end FourthStreamed.Win071Fine.S044
end

section
namespace FourthStreamed.Win071Fine.S045
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S044.state (steps.drop 44) 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S044.state w45 h45=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 45) state := by
  have split : steps.take 45 = (steps.take 44)++[(w45,h45)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S044.trace valid
end FourthStreamed.Win071Fine.S045
end

section
namespace FourthStreamed.Win071Fine.S046
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S044.state (steps.drop 44) 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S045.state w46 h46=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 46) state := by
  have split : steps.take 46 = (steps.take 45)++[(w46,h46)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S045.trace valid
end FourthStreamed.Win071Fine.S046
end

section
namespace FourthStreamed.Win071Fine.S047
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S044.state (steps.drop 44) 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S046.state w47 h47=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 47) state := by
  have split : steps.take 47 = (steps.take 46)++[(w47,h47)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S046.trace valid
end FourthStreamed.Win071Fine.S047
end

section
namespace FourthStreamed.Win071Fine.S048
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S044.state (steps.drop 44) 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S047.state w48 h48=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 48) state := by
  have split : steps.take 48 = (steps.take 47)++[(w48,h48)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S047.trace valid
end FourthStreamed.Win071Fine.S048
end

section
namespace FourthStreamed.Win071Fine.S049
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S048.state (steps.drop 48) 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S048.state w49 h49=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 49) state := by
  have split : steps.take 49 = (steps.take 48)++[(w49,h49)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S048.trace valid
end FourthStreamed.Win071Fine.S049
end

section
namespace FourthStreamed.Win071Fine.S050
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S048.state (steps.drop 48) 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S049.state w50 h50=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 50) state := by
  have split : steps.take 50 = (steps.take 49)++[(w50,h50)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S049.trace valid
end FourthStreamed.Win071Fine.S050
end

section
namespace FourthStreamed.Win071Fine.S051
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S048.state (steps.drop 48) 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S050.state w51 h51=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 51) state := by
  have split : steps.take 51 = (steps.take 50)++[(w51,h51)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S050.trace valid
end FourthStreamed.Win071Fine.S051
end

section
namespace FourthStreamed.Win071Fine.S052
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S048.state (steps.drop 48) 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S051.state w52 h52=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 52) state := by
  have split : steps.take 52 = (steps.take 51)++[(w52,h52)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S051.trace valid
end FourthStreamed.Win071Fine.S052
end

section
namespace FourthStreamed.Win071Fine.S053
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S052.state (steps.drop 52) 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S052.state w53 h53=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 53) state := by
  have split : steps.take 53 = (steps.take 52)++[(w53,h53)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S052.trace valid
end FourthStreamed.Win071Fine.S053
end

section
namespace FourthStreamed.Win071Fine.S054
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S052.state (steps.drop 52) 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S053.state w54 h54=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 54) state := by
  have split : steps.take 54 = (steps.take 53)++[(w54,h54)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S053.trace valid
end FourthStreamed.Win071Fine.S054
end

section
namespace FourthStreamed.Win071Fine.S055
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S052.state (steps.drop 52) 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S054.state w55 h55=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 55) state := by
  have split : steps.take 55 = (steps.take 54)++[(w55,h55)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S054.trace valid
end FourthStreamed.Win071Fine.S055
end

section
namespace FourthStreamed.Win071Fine.S056
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S052.state (steps.drop 52) 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S055.state w56 h56=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 56) state := by
  have split : steps.take 56 = (steps.take 55)++[(w56,h56)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S055.trace valid
end FourthStreamed.Win071Fine.S056
end

section
namespace FourthStreamed.Win071Fine.S057
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S056.state (steps.drop 56) 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S056.state w57 h57=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 57) state := by
  have split : steps.take 57 = (steps.take 56)++[(w57,h57)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S056.trace valid
end FourthStreamed.Win071Fine.S057
end

section
namespace FourthStreamed.Win071Fine.S058
open FourthWindowWitness FourthWindowCheckpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
noncomputable def state : Saved := eval% FourthExchange.Detached.proposed c FourthStreamed.Win071Fine.S056.state (steps.drop 56) 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem valid : advance c FourthStreamed.Win071Fine.S057.state w58 h58=state := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace : Chain c seed (steps.take 58) state := by
  have split : steps.take 58 = (steps.take 57)++[(w58,h58)] := by decide +kernel
  rw [split]; exact extend FourthStreamed.Win071Fine.S057.trace valid
end FourthStreamed.Win071Fine.S058
end

section
namespace FourthLight152
open FourthWindow FourthWindowCheckpoint
noncomputable def win : Window := merged (unpack FourthStreamed.Win071Fine.S058.state) [(55,0)]
def hit (w : Window) (q : Nat) : Bool := decide (q+2<388418762) && (decide (w.offset≤q+2) && w.bits.testBit (q+2-w.offset))
def g0 : List Nat := [239705649,239924439,240016766,240364970,240656833,241356883,241520868,242880314,243550777,244106786,244440574,244631467,245164264,245879896,246094278,246296389,247013456,247371000,247572625,248002210,248015249,248208131,248329953,248645008]
def g1 : List Nat := [249881951,251700996,251842442,251917966,252750746,252933604,252949227,253749331,254000501,254364732,254678647,254880862,255183871,255588971,256218899,256992854,257138701,257432433,257651954,257905220,258009532,258221913,259138543,259246391]
def g2 : List Nat := [259321908,259749777,260015668,260107577,260707697,260951875,262157260,263008977,263649088,263754427,263875535,264260296,264432455,264869219,265336865,265609358,266126131,267550765,271046543,272254019,272494886,273936924,274867711,274947560]
def g3 : List Nat := [276394171,277555435,278225313,279306401,279403827,279835475,281217926,281368637,281541612,281727847,283575060,284822578,284916843,286167142,286339991,286827558,287066534,287444301,287666627,287753168,288318707,290834142,291343846,292303207]
def g4 : List Nat := [293145295,293784921,293951816,296209824,296391044,296967321,297117029,297440131,297852075,298297339,298446463,300821652,300826814,301448187,305397406,305724602,308450572,309558224,313874796,317820140,319283238,319721793,320643714,322339317]
def g5 : List Nat := [322421971,322662328,323544328,326724048,326833482,326864292,327126749,329594214,329747679,337484005,340035528,341276144,342001228,342235193,342458630,347021481,348676316,348818823,350988574,351468664,351531194,353878006,356349228,356806239]
def g6 : List Nat := [357074850,357536128,360829873,360858019,361355082,364157951,368715011,369846803,370364164,371922384,373822151,374378759,374516975,374760959,381466541,381568500,382579718,383597111,388498007,389522875,391161148,391879749,399211736,410530160]
def g7 : List Nat := [413608543,414745605,418103479,420568071,422699694,428024152,431057615,432595785,439125311,445181192,446192930,446201640,449768788,453245352,453511215,455712154,487527236,488176612,518067655,547945620,549925117,557827601,575889081,660329645]
def g8 : List Nat := [716306293]
def gaps : List Nat := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8
end FourthLight152
end

section
namespace FourthLight152
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem starts : 239061468≤win.offset := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem p0 : (g0.filter (hit win)).length=0 := by decide +kernel
end FourthLight152
end

section
namespace FourthLight152
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem p1 : (g1.filter (hit win)).length=0 := by decide +kernel
end FourthLight152
end

section
namespace FourthLight152
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem p2 : (g2.filter (hit win)).length=0 := by decide +kernel
end FourthLight152
end

section
namespace FourthLight152
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem p3 : (g3.filter (hit win)).length=0 := by decide +kernel
end FourthLight152
end

section
namespace FourthLight152
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem p4 : (g4.filter (hit win)).length=0 := by decide +kernel
end FourthLight152
end

section
namespace FourthLight152
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem p5 : (g5.filter (hit win)).length=13 := by decide +kernel
end FourthLight152
end

section
namespace FourthLight152
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem p6 : (g6.filter (hit win)).length=18 := by decide +kernel
end FourthLight152
end

section
namespace FourthLight152
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem p7 : (g7.filter (hit win)).length=0 := by decide +kernel
end FourthLight152
end

section
namespace FourthLight152
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem p8 : (g8.filter (hit win)).length=0 := by decide +kernel
end FourthLight152
end

section
namespace FourthLight152
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem filled : (gaps.filter (hit win)).length=31 := by
  simp only [gaps,List.filter_append,List.length_append,p0,p1,p2,p3,p4,p5,p6,p7,p8]
end FourthLight152
end

section
namespace FourthWindowInputs

def ws0 : List Nat := []
def m0 : List Nat := [0]
theorem low0 : FourthWindow.lowers 1417710524 75 ws0 = m0 := rfl

def ws1 : List Nat := 10 :: ws0
def m1 : List Nat := [0, 10, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step1 : FourthWindow.lowerNext 1417710524 75 10 m0 = m1 := by decide +kernel
theorem low1 : FourthWindow.lowers 1417710524 75 ws1 = m1 := by rw [ws1,FourthWindow.lowers,low0,step1]

def ws2 : List Nat := 61 :: ws1
def m2 : List Nat := [0, 10, 71, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step2 : FourthWindow.lowerNext 1417710524 75 61 m1 = m2 := by decide +kernel
theorem low2 : FourthWindow.lowers 1417710524 75 ws2 = m2 := by rw [ws2,FourthWindow.lowers,low1,step2]

def ws3 : List Nat := 119 :: ws2
def m3 : List Nat := [0, 10, 71, 190, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step3 : FourthWindow.lowerNext 1417710524 75 119 m2 = m3 := by decide +kernel
theorem low3 : FourthWindow.lowers 1417710524 75 ws3 = m3 := by rw [ws3,FourthWindow.lowers,low2,step3]

def ws4 : List Nat := 348 :: ws3
def m4 : List Nat := [0, 10, 71, 190, 538, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step4 : FourthWindow.lowerNext 1417710524 75 348 m3 = m4 := by decide +kernel
theorem low4 : FourthWindow.lowers 1417710524 75 ws4 = m4 := by rw [ws4,FourthWindow.lowers,low3,step4]

def ws5 : List Nat := 543 :: ws4
def m5 : List Nat := [0, 10, 71, 190, 538, 1081, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step5 : FourthWindow.lowerNext 1417710524 75 543 m4 = m5 := by decide +kernel
theorem low5 : FourthWindow.lowers 1417710524 75 ws5 = m5 := by rw [ws5,FourthWindow.lowers,low4,step5]

def ws6 : List Nat := 1166 :: ws5
def m6 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step6 : FourthWindow.lowerNext 1417710524 75 1166 m5 = m6 := by decide +kernel
theorem low6 : FourthWindow.lowers 1417710524 75 ws6 = m6 := by rw [ws6,FourthWindow.lowers,low5,step6]

def ws7 : List Nat := 2947 :: ws6
def m7 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step7 : FourthWindow.lowerNext 1417710524 75 2947 m6 = m7 := by decide +kernel
theorem low7 : FourthWindow.lowers 1417710524 75 ws7 = m7 := by rw [ws7,FourthWindow.lowers,low6,step7]

def ws8 : List Nat := 3848 :: ws7
def m8 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step8 : FourthWindow.lowerNext 1417710524 75 3848 m7 = m8 := by decide +kernel
theorem low8 : FourthWindow.lowers 1417710524 75 ws8 = m8 := by rw [ws8,FourthWindow.lowers,low7,step8]

def ws9 : List Nat := 7809 :: ws8
def m9 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step9 : FourthWindow.lowerNext 1417710524 75 7809 m8 = m9 := by decide +kernel
theorem low9 : FourthWindow.lowers 1417710524 75 ws9 = m9 := by rw [ws9,FourthWindow.lowers,low8,step9]

def ws10 : List Nat := 11774 :: ws9
def m10 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step10 : FourthWindow.lowerNext 1417710524 75 11774 m9 = m10 := by decide +kernel
theorem low10 : FourthWindow.lowers 1417710524 75 ws10 = m10 := by rw [ws10,FourthWindow.lowers,low9,step10]

def ws11 : List Nat := 14245 :: ws10
def m11 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step11 : FourthWindow.lowerNext 1417710524 75 14245 m10 = m11 := by decide +kernel
theorem low11 : FourthWindow.lowers 1417710524 75 ws11 = m11 := by rw [ws11,FourthWindow.lowers,low10,step11]

def ws12 : List Nat := 20332 :: ws11
def m12 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step12 : FourthWindow.lowerNext 1417710524 75 20332 m11 = m12 := by decide +kernel
theorem low12 : FourthWindow.lowers 1417710524 75 ws12 = m12 := by rw [ws12,FourthWindow.lowers,low11,step12]

end FourthWindowInputs
end

section
namespace FourthWindowInputs

def ws13 : List Nat := 32877 :: ws12
def m13 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step13 : FourthWindow.lowerNext 1417710524 75 32877 m12 = m13 := by decide +kernel
theorem low13 : FourthWindow.lowers 1417710524 75 ws13 = m13 := by rw [ws13,FourthWindow.lowers,low12,step13]

def ws14 : List Nat := 50489 :: ws13
def m14 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step14 : FourthWindow.lowerNext 1417710524 75 50489 m13 = m14 := by decide +kernel
theorem low14 : FourthWindow.lowers 1417710524 75 ws14 = m14 := by rw [ws14,FourthWindow.lowers,low13,step14]

def ws15 : List Nat := 57691 :: ws14
def m15 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step15 : FourthWindow.lowerNext 1417710524 75 57691 m14 = m15 := by decide +kernel
theorem low15 : FourthWindow.lowers 1417710524 75 ws15 = m15 := by rw [ws15,FourthWindow.lowers,low14,step15]

def ws16 : List Nat := 83963 :: ws15
def m16 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step16 : FourthWindow.lowerNext 1417710524 75 83963 m15 = m16 := by decide +kernel
theorem low16 : FourthWindow.lowers 1417710524 75 ws16 = m16 := by rw [ws16,FourthWindow.lowers,low15,step16]

def ws17 : List Nat := 105882 :: ws16
def m17 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step17 : FourthWindow.lowerNext 1417710524 75 105882 m16 = m17 := by decide +kernel
theorem low17 : FourthWindow.lowers 1417710524 75 ws17 = m17 := by rw [ws17,FourthWindow.lowers,low16,step17]

def ws18 : List Nat := 118326 :: ws17
def m18 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step18 : FourthWindow.lowerNext 1417710524 75 118326 m17 = m18 := by decide +kernel
theorem low18 : FourthWindow.lowers 1417710524 75 ws18 = m18 := by rw [ws18,FourthWindow.lowers,low17,step18]

def ws19 : List Nat := 162292 :: ws18
def m19 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step19 : FourthWindow.lowerNext 1417710524 75 162292 m18 = m19 := by decide +kernel
theorem low19 : FourthWindow.lowers 1417710524 75 ws19 = m19 := by rw [ws19,FourthWindow.lowers,low18,step19]

def ws20 : List Nat := 197743 :: ws19
def m20 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step20 : FourthWindow.lowerNext 1417710524 75 197743 m19 = m20 := by decide +kernel
theorem low20 : FourthWindow.lowers 1417710524 75 ws20 = m20 := by rw [ws20,FourthWindow.lowers,low19,step20]

def ws21 : List Nat := 261426 :: ws20
def m21 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step21 : FourthWindow.lowerNext 1417710524 75 261426 m20 = m21 := by decide +kernel
theorem low21 : FourthWindow.lowers 1417710524 75 ws21 = m21 := by rw [ws21,FourthWindow.lowers,low20,step21]

def ws22 : List Nat := 368872 :: ws21
def m22 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step22 : FourthWindow.lowerNext 1417710524 75 368872 m21 = m22 := by decide +kernel
theorem low22 : FourthWindow.lowers 1417710524 75 ws22 = m22 := by rw [ws22,FourthWindow.lowers,low21,step22]

def ws23 : List Nat := 433585 :: ws22
def m23 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step23 : FourthWindow.lowerNext 1417710524 75 433585 m22 = m23 := by decide +kernel
theorem low23 : FourthWindow.lowers 1417710524 75 ws23 = m23 := by rw [ws23,FourthWindow.lowers,low22,step23]

def ws24 : List Nat := 468962 :: ws23
def m24 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step24 : FourthWindow.lowerNext 1417710524 75 468962 m23 = m24 := by decide +kernel
theorem low24 : FourthWindow.lowers 1417710524 75 ws24 = m24 := by rw [ws24,FourthWindow.lowers,low23,step24]

end FourthWindowInputs
end

section
namespace FourthWindowInputs

def ws25 : List Nat := 546165 :: ws24
def m25 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step25 : FourthWindow.lowerNext 1417710524 75 546165 m24 = m25 := by decide +kernel
theorem low25 : FourthWindow.lowers 1417710524 75 ws25 = m25 := by rw [ws25,FourthWindow.lowers,low24,step25]

def ws26 : List Nat := 588159 :: ws25
def m26 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step26 : FourthWindow.lowerNext 1417710524 75 588159 m25 = m26 := by decide +kernel
theorem low26 : FourthWindow.lowers 1417710524 75 ws26 = m26 := by rw [ws26,FourthWindow.lowers,low25,step26]

def ws27 : List Nat := 679364 :: ws26
def m27 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step27 : FourthWindow.lowerNext 1417710524 75 679364 m26 = m27 := by decide +kernel
theorem low27 : FourthWindow.lowers 1417710524 75 ws27 = m27 := by rw [ws27,FourthWindow.lowers,low26,step27]

def ws28 : List Nat := 1083936 :: ws27
def m28 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step28 : FourthWindow.lowerNext 1417710524 75 1083936 m27 = m28 := by decide +kernel
theorem low28 : FourthWindow.lowers 1417710524 75 ws28 = m28 := by rw [ws28,FourthWindow.lowers,low27,step28]

def ws29 : List Nat := 1227083 :: ws28
def m29 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step29 : FourthWindow.lowerNext 1417710524 75 1227083 m28 = m29 := by decide +kernel
theorem low29 : FourthWindow.lowers 1417710524 75 ws29 = m29 := by rw [ws29,FourthWindow.lowers,low28,step29]

def ws30 : List Nat := 1467814 :: ws29
def m30 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step30 : FourthWindow.lowerNext 1417710524 75 1467814 m29 = m30 := by decide +kernel
theorem low30 : FourthWindow.lowers 1417710524 75 ws30 = m30 := by rw [ws30,FourthWindow.lowers,low29,step30]

def ws31 : List Nat := 1555421 :: ws30
def m31 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step31 : FourthWindow.lowerNext 1417710524 75 1555421 m30 = m31 := by decide +kernel
theorem low31 : FourthWindow.lowers 1417710524 75 ws31 = m31 := by rw [ws31,FourthWindow.lowers,low30,step31]

def ws32 : List Nat := 2053685 :: ws31
def m32 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step32 : FourthWindow.lowerNext 1417710524 75 2053685 m31 = m32 := by decide +kernel
theorem low32 : FourthWindow.lowers 1417710524 75 ws32 = m32 := by rw [ws32,FourthWindow.lowers,low31,step32]

def ws33 : List Nat := 2166190 :: ws32
def m33 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step33 : FourthWindow.lowerNext 1417710524 75 2166190 m32 = m33 := by decide +kernel
theorem low33 : FourthWindow.lowers 1417710524 75 ws33 = m33 := by rw [ws33,FourthWindow.lowers,low32,step33]

def ws34 : List Nat := 2531555 :: ws33
def m34 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step34 : FourthWindow.lowerNext 1417710524 75 2531555 m33 = m34 := by decide +kernel
theorem low34 : FourthWindow.lowers 1417710524 75 ws34 = m34 := by rw [ws34,FourthWindow.lowers,low33,step34]

def ws35 : List Nat := 2941299 :: ws34
def m35 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step35 : FourthWindow.lowerNext 1417710524 75 2941299 m34 = m35 := by decide +kernel
theorem low35 : FourthWindow.lowers 1417710524 75 ws35 = m35 := by rw [ws35,FourthWindow.lowers,low34,step35]

def ws36 : List Nat := 3240818 :: ws35
def m36 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step36 : FourthWindow.lowerNext 1417710524 75 3240818 m35 = m36 := by decide +kernel
theorem low36 : FourthWindow.lowers 1417710524 75 ws36 = m36 := by rw [ws36,FourthWindow.lowers,low35,step36]

end FourthWindowInputs
end

section
namespace FourthWindowInputs

def ws37 : List Nat := 3732271 :: ws36
def m37 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step37 : FourthWindow.lowerNext 1417710524 75 3732271 m36 = m37 := by decide +kernel
theorem low37 : FourthWindow.lowers 1417710524 75 ws37 = m37 := by rw [ws37,FourthWindow.lowers,low36,step37]

def ws38 : List Nat := 4277607 :: ws37
def m38 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step38 : FourthWindow.lowerNext 1417710524 75 4277607 m37 = m38 := by decide +kernel
theorem low38 : FourthWindow.lowers 1417710524 75 ws38 = m38 := by rw [ws38,FourthWindow.lowers,low37,step38]

def ws39 : List Nat := 4472013 :: ws38
def m39 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step39 : FourthWindow.lowerNext 1417710524 75 4472013 m38 = m39 := by decide +kernel
theorem low39 : FourthWindow.lowers 1417710524 75 ws39 = m39 := by rw [ws39,FourthWindow.lowers,low38,step39]

def ws40 : List Nat := 5545264 :: ws39
def m40 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step40 : FourthWindow.lowerNext 1417710524 75 5545264 m39 = m40 := by decide +kernel
theorem low40 : FourthWindow.lowers 1417710524 75 ws40 = m40 := by rw [ws40,FourthWindow.lowers,low39,step40]

def ws41 : List Nat := 5781200 :: ws40
def m41 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step41 : FourthWindow.lowerNext 1417710524 75 5781200 m40 = m41 := by decide +kernel
theorem low41 : FourthWindow.lowers 1417710524 75 ws41 = m41 := by rw [ws41,FourthWindow.lowers,low40,step41]

def ws42 : List Nat := 6275577 :: ws41
def m42 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step42 : FourthWindow.lowerNext 1417710524 75 6275577 m41 = m42 := by decide +kernel
theorem low42 : FourthWindow.lowers 1417710524 75 ws42 = m42 := by rw [ws42,FourthWindow.lowers,low41,step42]

def ws43 : List Nat := 6534330 :: ws42
def m43 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step43 : FourthWindow.lowerNext 1417710524 75 6534330 m42 = m43 := by decide +kernel
theorem low43 : FourthWindow.lowers 1417710524 75 ws43 = m43 := by rw [ws43,FourthWindow.lowers,low42,step43]

def ws44 : List Nat := 8258831 :: ws43
def m44 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step44 : FourthWindow.lowerNext 1417710524 75 8258831 m43 = m44 := by decide +kernel
theorem low44 : FourthWindow.lowers 1417710524 75 ws44 = m44 := by rw [ws44,FourthWindow.lowers,low43,step44]

def ws45 : List Nat := 10304056 :: ws44
def m45 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step45 : FourthWindow.lowerNext 1417710524 75 10304056 m44 = m45 := by decide +kernel
theorem low45 : FourthWindow.lowers 1417710524 75 ws45 = m45 := by rw [ws45,FourthWindow.lowers,low44,step45]

def ws46 : List Nat := 11063491 :: ws45
def m46 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step46 : FourthWindow.lowerNext 1417710524 75 11063491 m45 = m46 := by decide +kernel
theorem low46 : FourthWindow.lowers 1417710524 75 ws46 = m46 := by rw [ws46,FourthWindow.lowers,low45,step46]

def ws47 : List Nat := 11458577 :: ws46
def m47 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step47 : FourthWindow.lowerNext 1417710524 75 11458577 m46 = m47 := by decide +kernel
theorem low47 : FourthWindow.lowers 1417710524 75 ws47 = m47 := by rw [ws47,FourthWindow.lowers,low46,step47]

def ws48 : List Nat := 12280398 :: ws47
def m48 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step48 : FourthWindow.lowerNext 1417710524 75 12280398 m47 = m48 := by decide +kernel
theorem low48 : FourthWindow.lowers 1417710524 75 ws48 = m48 := by rw [ws48,FourthWindow.lowers,low47,step48]

end FourthWindowInputs
end

section
namespace FourthWindowInputs

def ws49 : List Nat := 13595036 :: ws48
def m49 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step49 : FourthWindow.lowerNext 1417710524 75 13595036 m48 = m49 := by decide +kernel
theorem low49 : FourthWindow.lowers 1417710524 75 ws49 = m49 := by rw [ws49,FourthWindow.lowers,low48,step49]

def ws50 : List Nat := 14055844 :: ws49
def m50 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step50 : FourthWindow.lowerNext 1417710524 75 14055844 m49 = m50 := by decide +kernel
theorem low50 : FourthWindow.lowers 1417710524 75 ws50 = m50 := by rw [ws50,FourthWindow.lowers,low49,step50]

def ws51 : List Nat := 16538025 :: ws50
def m51 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step51 : FourthWindow.lowerNext 1417710524 75 16538025 m50 = m51 := by decide +kernel
theorem low51 : FourthWindow.lowers 1417710524 75 ws51 = m51 := by rw [ws51,FourthWindow.lowers,low50,step51]

def ws52 : List Nat := 18176960 :: ws51
def m52 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step52 : FourthWindow.lowerNext 1417710524 75 18176960 m51 = m52 := by decide +kernel
theorem low52 : FourthWindow.lowers 1417710524 75 ws52 = m52 := by rw [ws52,FourthWindow.lowers,low51,step52]

def ws53 : List Nat := 19934794 :: ws52
def m53 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step53 : FourthWindow.lowerNext 1417710524 75 19934794 m52 = m53 := by decide +kernel
theorem low53 : FourthWindow.lowers 1417710524 75 ws53 = m53 := by rw [ws53,FourthWindow.lowers,low52,step53]

def ws54 : List Nat := 21817143 :: ws53
def m54 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step54 : FourthWindow.lowerNext 1417710524 75 21817143 m53 = m54 := by decide +kernel
theorem low54 : FourthWindow.lowers 1417710524 75 ws54 = m54 := by rw [ws54,FourthWindow.lowers,low53,step54]

def ws55 : List Nat := 22473252 :: ws54
def m55 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step55 : FourthWindow.lowerNext 1417710524 75 22473252 m54 = m55 := by decide +kernel
theorem low55 : FourthWindow.lowers 1417710524 75 ws55 = m55 := by rw [ws55,FourthWindow.lowers,low54,step55]

def ws56 : List Nat := 24530581 :: ws55
def m56 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step56 : FourthWindow.lowerNext 1417710524 75 24530581 m55 = m56 := by decide +kernel
theorem low56 : FourthWindow.lowers 1417710524 75 ws56 = m56 := by rw [ws56,FourthWindow.lowers,low55,step56]

def ws57 : List Nat := 25978498 :: ws56
def m57 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step57 : FourthWindow.lowerNext 1417710524 75 25978498 m56 = m57 := by decide +kernel
theorem low57 : FourthWindow.lowers 1417710524 75 ws57 = m57 := by rw [ws57,FourthWindow.lowers,low56,step57]

def ws58 : List Nat := 26726033 :: ws57
def m58 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step58 : FourthWindow.lowerNext 1417710524 75 26726033 m57 = m58 := by decide +kernel
theorem low58 : FourthWindow.lowers 1417710524 75 ws58 = m58 := by rw [ws58,FourthWindow.lowers,low57,step58]

def ws59 : List Nat := 30708545 :: ws58
def m59 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step59 : FourthWindow.lowerNext 1417710524 75 30708545 m58 = m59 := by decide +kernel
theorem low59 : FourthWindow.lowers 1417710524 75 ws59 = m59 := by rw [ws59,FourthWindow.lowers,low58,step59]

def ws60 : List Nat := 37011975 :: ws59
def m60 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step60 : FourthWindow.lowerNext 1417710524 75 37011975 m59 = m60 := by decide +kernel
theorem low60 : FourthWindow.lowers 1417710524 75 ws60 = m60 := by rw [ws60,FourthWindow.lowers,low59,step60]

end FourthWindowInputs
end

section
namespace FourthWindowInputs

def ws61 : List Nat := 38978966 :: ws60
def m61 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step61 : FourthWindow.lowerNext 1417710524 75 38978966 m60 = m61 := by decide +kernel
theorem low61 : FourthWindow.lowers 1417710524 75 ws61 = m61 := by rw [ws61,FourthWindow.lowers,low60,step61]

def ws62 : List Nat := 39991354 :: ws61
def m62 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step62 : FourthWindow.lowerNext 1417710524 75 39991354 m61 = m62 := by decide +kernel
theorem low62 : FourthWindow.lowers 1417710524 75 ws62 = m62 := by rw [ws62,FourthWindow.lowers,low61,step62]

def ws63 : List Nat := 42075163 :: ws62
def m63 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step63 : FourthWindow.lowerNext 1417710524 75 42075163 m62 = m63 := by decide +kernel
theorem low63 : FourthWindow.lowers 1417710524 75 ws63 = m63 := by rw [ws63,FourthWindow.lowers,low62,step63]

def ws64 : List Nat := 50015053 :: ws63
def m64 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step64 : FourthWindow.lowerNext 1417710524 75 50015053 m63 = m64 := by decide +kernel
theorem low64 : FourthWindow.lowers 1417710524 75 ws64 = m64 := by rw [ws64,FourthWindow.lowers,low63,step64]

def ws65 : List Nat := 53741324 :: ws64
def m65 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step65 : FourthWindow.lowerNext 1417710524 75 53741324 m64 = m65 := by decide +kernel
theorem low65 : FourthWindow.lowers 1417710524 75 ws65 = m65 := by rw [ws65,FourthWindow.lowers,low64,step65]

def ws66 : List Nat := 60409697 :: ws65
def m66 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step66 : FourthWindow.lowerNext 1417710524 75 60409697 m65 = m66 := by decide +kernel
theorem low66 : FourthWindow.lowers 1417710524 75 ws66 = m66 := by rw [ws66,FourthWindow.lowers,low65,step66]

def ws67 : List Nat := 61814515 :: ws66
def m67 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step67 : FourthWindow.lowerNext 1417710524 75 61814515 m66 = m67 := by decide +kernel
theorem low67 : FourthWindow.lowers 1417710524 75 ws67 = m67 := by rw [ws67,FourthWindow.lowers,low66,step67]

def ws68 : List Nat := 64697512 :: ws67
def m68 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step68 : FourthWindow.lowerNext 1417710524 75 64697512 m67 = m68 := by decide +kernel
theorem low68 : FourthWindow.lowers 1417710524 75 ws68 = m68 := by rw [ws68,FourthWindow.lowers,low67,step68]

def ws69 : List Nat := 69209634 :: ws68
def m69 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step69 : FourthWindow.lowerNext 1417710524 75 69209634 m68 = m69 := by decide +kernel
theorem low69 : FourthWindow.lowers 1417710524 75 ws69 = m69 := by rw [ws69,FourthWindow.lowers,low68,step69]

def ws70 : List Nat := 75588028 :: ws69
def m70 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1417710524, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step70 : FourthWindow.lowerNext 1417710524 75 75588028 m69 = m70 := by decide +kernel
theorem low70 : FourthWindow.lowers 1417710524 75 ws70 = m70 := by rw [ws70,FourthWindow.lowers,low69,step70]

def ws71 : List Nat := 80653661 :: ws70
def m71 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1417710524, 1417710524, 1417710524, 1417710524]
private theorem step71 : FourthWindow.lowerNext 1417710524 75 80653661 m70 = m71 := by decide +kernel
theorem low71 : FourthWindow.lowers 1417710524 75 ws71 = m71 := by rw [ws71,FourthWindow.lowers,low70,step71]

def ws72 : List Nat := 85969737 :: ws71
def m72 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1417710524, 1417710524, 1417710524]
private theorem step72 : FourthWindow.lowerNext 1417710524 75 85969737 m71 = m72 := by decide +kernel
theorem low72 : FourthWindow.lowers 1417710524 75 ws72 = m72 := by rw [ws72,FourthWindow.lowers,low71,step72]

end FourthWindowInputs
end

section
namespace FourthWindowInputs

def ws73 : List Nat := 89656928 :: ws72
def m73 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1417710524, 1417710524]
private theorem step73 : FourthWindow.lowerNext 1417710524 75 89656928 m72 = m73 := by decide +kernel
theorem low73 : FourthWindow.lowers 1417710524 75 ws73 = m73 := by rw [ws73,FourthWindow.lowers,low72,step73]

def ws74 : List Nat := 95408521 :: ws73
def m74 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1292227193, 1417710524]
private theorem step74 : FourthWindow.lowerNext 1417710524 75 95408521 m73 = m74 := by decide +kernel
theorem low74 : FourthWindow.lowers 1417710524 75 ws74 = m74 := by rw [ws74,FourthWindow.lowers,low73,step74]

def ws75 : List Nat := 103502487 :: ws74
def m75 : List Nat := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1292227193, 1395729680]
private theorem step75 : FourthWindow.lowerNext 1417710524 75 103502487 m74 = m75 := by decide +kernel
theorem low75 : FourthWindow.lowers 1417710524 75 ws75 = m75 := by rw [ws75,FourthWindow.lowers,low74,step75]

def ws76 : List Nat := 107737340 :: ws75
private theorem step76 : FourthWindow.lowerNext 1417710524 75 107737340 m75 = m75 := by decide +kernel
theorem low76 : FourthWindow.lowers 1417710524 75 ws76 = m75 := by rw [ws76,FourthWindow.lowers,low75,step76]

def ws77 : List Nat := 116595554 :: ws76
private theorem step77 : FourthWindow.lowerNext 1417710524 75 116595554 m75 = m75 := by decide +kernel
theorem low77 : FourthWindow.lowers 1417710524 75 ws77 = m75 := by rw [ws77,FourthWindow.lowers,low76,step77]

def ws78 : List Nat := 128423603 :: ws77
private theorem step78 : FourthWindow.lowerNext 1417710524 75 128423603 m75 = m75 := by decide +kernel
theorem low78 : FourthWindow.lowers 1417710524 75 ws78 = m75 := by rw [ws78,FourthWindow.lowers,low77,step78]

def ws79 : List Nat := 130893217 :: ws78
private theorem step79 : FourthWindow.lowerNext 1417710524 75 130893217 m75 = m75 := by decide +kernel
theorem low79 : FourthWindow.lowers 1417710524 75 ws79 = m75 := by rw [ws79,FourthWindow.lowers,low78,step79]

def ws80 : List Nat := 143779788 :: ws79
private theorem step80 : FourthWindow.lowerNext 1417710524 75 143779788 m75 = m75 := by decide +kernel
theorem low80 : FourthWindow.lowers 1417710524 75 ws80 = m75 := by rw [ws80,FourthWindow.lowers,low79,step80]

def ws81 : List Nat := 146467188 :: ws80
private theorem step81 : FourthWindow.lowerNext 1417710524 75 146467188 m75 = m75 := by decide +kernel
theorem low81 : FourthWindow.lowers 1417710524 75 ws81 = m75 := by rw [ws81,FourthWindow.lowers,low80,step81]

def ws82 : List Nat := 154755766 :: ws81
private theorem step82 : FourthWindow.lowerNext 1417710524 75 154755766 m75 = m75 := by decide +kernel
theorem low82 : FourthWindow.lowers 1417710524 75 ws82 = m75 := by rw [ws82,FourthWindow.lowers,low81,step82]

def ws83 : List Nat := 160473625 :: ws82
private theorem step83 : FourthWindow.lowerNext 1417710524 75 160473625 m75 = m75 := by decide +kernel
theorem low83 : FourthWindow.lowers 1417710524 75 ws83 = m75 := by rw [ws83,FourthWindow.lowers,low82,step83]

def ws84 : List Nat := 169345680 :: ws83
private theorem step84 : FourthWindow.lowerNext 1417710524 75 169345680 m75 = m75 := by decide +kernel
theorem low84 : FourthWindow.lowers 1417710524 75 ws84 = m75 := by rw [ws84,FourthWindow.lowers,low83,step84]

end FourthWindowInputs
end

section
namespace FourthWindowInputs

def ws85 : List Nat := 181741270 :: ws84
private theorem step85 : FourthWindow.lowerNext 1417710524 75 181741270 m75 = m75 := by decide +kernel
theorem low85 : FourthWindow.lowers 1417710524 75 ws85 = m75 := by rw [ws85,FourthWindow.lowers,low84,step85]

def ws86 : List Nat := 188188231 :: ws85
private theorem step86 : FourthWindow.lowerNext 1417710524 75 188188231 m75 = m75 := by decide +kernel
theorem low86 : FourthWindow.lowers 1417710524 75 ws86 = m75 := by rw [ws86,FourthWindow.lowers,low85,step86]

def ws87 : List Nat := 191475284 :: ws86
private theorem step87 : FourthWindow.lowerNext 1417710524 75 191475284 m75 = m75 := by decide +kernel
theorem low87 : FourthWindow.lowers 1417710524 75 ws87 = m75 := by rw [ws87,FourthWindow.lowers,low86,step87]

def ws88 : List Nat := 198178383 :: ws87
private theorem step88 : FourthWindow.lowerNext 1417710524 75 198178383 m75 = m75 := by decide +kernel
theorem low88 : FourthWindow.lowers 1417710524 75 ws88 = m75 := by rw [ws88,FourthWindow.lowers,low87,step88]

def ws89 : List Nat := 219346552 :: ws88
private theorem step89 : FourthWindow.lowerNext 1417710524 75 219346552 m75 = m75 := by decide +kernel
theorem low89 : FourthWindow.lowers 1417710524 75 ws89 = m75 := by rw [ws89,FourthWindow.lowers,low88,step89]

def ws90 : List Nat := 234371394 :: ws89
private theorem step90 : FourthWindow.lowerNext 1417710524 75 234371394 m75 = m75 := by decide +kernel
theorem low90 : FourthWindow.lowers 1417710524 75 ws90 = m75 := by rw [ws90,FourthWindow.lowers,low89,step90]

def ws91 : List Nat := 242166869 :: ws90
private theorem step91 : FourthWindow.lowerNext 1417710524 75 242166869 m75 = m75 := by decide +kernel
theorem low91 : FourthWindow.lowers 1417710524 75 ws91 = m75 := by rw [ws91,FourthWindow.lowers,low90,step91]

def ws92 : List Nat := 258339575 :: ws91
private theorem step92 : FourthWindow.lowerNext 1417710524 75 258339575 m75 = m75 := by decide +kernel
theorem low92 : FourthWindow.lowers 1417710524 75 ws92 = m75 := by rw [ws92,FourthWindow.lowers,low91,step92]

def ws93 : List Nat := 266723142 :: ws92
private theorem step93 : FourthWindow.lowerNext 1417710524 75 266723142 m75 = m75 := by decide +kernel
theorem low93 : FourthWindow.lowers 1417710524 75 ws93 = m75 := by rw [ws93,FourthWindow.lowers,low92,step93]

def ws94 : List Nat := 279679019 :: ws93
private theorem step94 : FourthWindow.lowerNext 1417710524 75 279679019 m75 = m75 := by decide +kernel
theorem low94 : FourthWindow.lowers 1417710524 75 ws94 = m75 := by rw [ws94,FourthWindow.lowers,low93,step94]

def ws95 : List Nat := 307000902 :: ws94
private theorem step95 : FourthWindow.lowerNext 1417710524 75 307000902 m75 = m75 := by decide +kernel
theorem low95 : FourthWindow.lowers 1417710524 75 ws95 = m75 := by rw [ws95,FourthWindow.lowers,low94,step95]

def ws96 : List Nat := 311742141 :: ws95
private theorem step96 : FourthWindow.lowerNext 1417710524 75 311742141 m75 = m75 := by decide +kernel
theorem low96 : FourthWindow.lowers 1417710524 75 ws96 = m75 := by rw [ws96,FourthWindow.lowers,low95,step96]

end FourthWindowInputs
end

section
namespace FourthWindowInputs

def ws97 : List Nat := 356925699 :: ws96
private theorem step97 : FourthWindow.lowerNext 1417710524 75 356925699 m75 = m75 := by decide +kernel
theorem low97 : FourthWindow.lowers 1417710524 75 ws97 = m75 := by rw [ws97,FourthWindow.lowers,low96,step97]

def ws98 : List Nat := 373025107 :: ws97
private theorem step98 : FourthWindow.lowerNext 1417710524 75 373025107 m75 = m75 := by decide +kernel
theorem low98 : FourthWindow.lowers 1417710524 75 ws98 = m75 := by rw [ws98,FourthWindow.lowers,low97,step98]

def ws99 : List Nat := 401060175 :: ws98
private theorem step99 : FourthWindow.lowerNext 1417710524 75 401060175 m75 = m75 := by decide +kernel
theorem low99 : FourthWindow.lowers 1417710524 75 ws99 = m75 := by rw [ws99,FourthWindow.lowers,low98,step99]

def ws100 : List Nat := 418622279 :: ws99
private theorem step100 : FourthWindow.lowerNext 1417710524 75 418622279 m75 = m75 := by decide +kernel
theorem low100 : FourthWindow.lowers 1417710524 75 ws100 = m75 := by rw [ws100,FourthWindow.lowers,low99,step100]

def ws101 : List Nat := 436754938 :: ws100
private theorem step101 : FourthWindow.lowerNext 1417710524 75 436754938 m75 = m75 := by decide +kernel
theorem low101 : FourthWindow.lowers 1417710524 75 ws101 = m75 := by rw [ws101,FourthWindow.lowers,low100,step101]

def ws102 : List Nat := 442928057 :: ws101
private theorem step102 : FourthWindow.lowerNext 1417710524 75 442928057 m75 = m75 := by decide +kernel
theorem low102 : FourthWindow.lowers 1417710524 75 ws102 = m75 := by rw [ws102,FourthWindow.lowers,low101,step102]

def ws103 : List Nat := 461840496 :: ws102
private theorem step103 : FourthWindow.lowerNext 1417710524 75 461840496 m75 = m75 := by decide +kernel
theorem low103 : FourthWindow.lowers 1417710524 75 ws103 = m75 := by rw [ws103,FourthWindow.lowers,low102,step103]

def ws104 : List Nat := 494699149 :: ws103
private theorem step104 : FourthWindow.lowerNext 1417710524 75 494699149 m75 = m75 := by decide +kernel
theorem low104 : FourthWindow.lowers 1417710524 75 ws104 = m75 := by rw [ws104,FourthWindow.lowers,low103,step104]

def ws105 : List Nat := 515237580 :: ws104
private theorem step105 : FourthWindow.lowerNext 1417710524 75 515237580 m75 = m75 := by decide +kernel
theorem low105 : FourthWindow.lowers 1417710524 75 ws105 = m75 := by rw [ws105,FourthWindow.lowers,low104,step105]

def ws106 : List Nat := 536408990 :: ws105
private theorem step106 : FourthWindow.lowerNext 1417710524 75 536408990 m75 = m75 := by decide +kernel
theorem low106 : FourthWindow.lowers 1417710524 75 ws106 = m75 := by rw [ws106,FourthWindow.lowers,low105,step106]

def ws107 : List Nat := 543609010 :: ws106
private theorem step107 : FourthWindow.lowerNext 1417710524 75 543609010 m75 = m75 := by decide +kernel
theorem low107 : FourthWindow.lowers 1417710524 75 ws107 = m75 := by rw [ws107,FourthWindow.lowers,low106,step107]

def ws108 : List Nat := 565644440 :: ws107
private theorem step108 : FourthWindow.lowerNext 1417710524 75 565644440 m75 = m75 := by decide +kernel
theorem low108 : FourthWindow.lowers 1417710524 75 ws108 = m75 := by rw [ws108,FourthWindow.lowers,low107,step108]

end FourthWindowInputs
end

section
namespace FourthWindowInputs

def ws109 : List Nat := 588343089 :: ws108
private theorem step109 : FourthWindow.lowerNext 1417710524 75 588343089 m75 = m75 := by decide +kernel
theorem low109 : FourthWindow.lowers 1417710524 75 ws109 = m75 := by rw [ws109,FourthWindow.lowers,low108,step109]

def ws110 : List Nat := 603850478 :: ws109
private theorem step110 : FourthWindow.lowerNext 1417710524 75 603850478 m75 = m75 := by decide +kernel
theorem low110 : FourthWindow.lowers 1417710524 75 ws110 = m75 := by rw [ws110,FourthWindow.lowers,low109,step110]

def ws111 : List Nat := 611718133 :: ws110
private theorem step111 : FourthWindow.lowerNext 1417710524 75 611718133 m75 = m75 := by decide +kernel
theorem low111 : FourthWindow.lowers 1417710524 75 ws111 = m75 := by rw [ws111,FourthWindow.lowers,low110,step111]

def ws112 : List Nat := 660550758 :: ws111
private theorem step112 : FourthWindow.lowerNext 1417710524 75 660550758 m75 = m75 := by decide +kernel
theorem low112 : FourthWindow.lowers 1417710524 75 ws112 = m75 := by rw [ws112,FourthWindow.lowers,low111,step112]

def ws113 : List Nat := 703429984 :: ws112
private theorem step113 : FourthWindow.lowerNext 1417710524 75 703429984 m75 = m75 := by decide +kernel
theorem low113 : FourthWindow.lowers 1417710524 75 ws113 = m75 := by rw [ws113,FourthWindow.lowers,low112,step113]

def ws114 : List Nat := 712250315 :: ws113
private theorem step114 : FourthWindow.lowerNext 1417710524 75 712250315 m75 = m75 := by decide +kernel
theorem low114 : FourthWindow.lowers 1417710524 75 ws114 = m75 := by rw [ws114,FourthWindow.lowers,low113,step114]

def ws115 : List Nat := 730139562 :: ws114
private theorem step115 : FourthWindow.lowerNext 1417710524 75 730139562 m75 = m75 := by decide +kernel
theorem low115 : FourthWindow.lowers 1417710524 75 ws115 = m75 := by rw [ws115,FourthWindow.lowers,low114,step115]

def ws116 : List Nat := 757602647 :: ws115
private theorem step116 : FourthWindow.lowerNext 1417710524 75 757602647 m75 = m75 := by decide +kernel
theorem low116 : FourthWindow.lowers 1417710524 75 ws116 = m75 := by rw [ws116,FourthWindow.lowers,low115,step116]

def ws117 : List Nat := 785833279 :: ws116
private theorem step117 : FourthWindow.lowerNext 1417710524 75 785833279 m75 = m75 := by decide +kernel
theorem low117 : FourthWindow.lowers 1417710524 75 ws117 = m75 := by rw [ws117,FourthWindow.lowers,low116,step117]

def ws118 : List Nat := 795416501 :: ws117
private theorem step118 : FourthWindow.lowerNext 1417710524 75 795416501 m75 = m75 := by decide +kernel
theorem low118 : FourthWindow.lowers 1417710524 75 ws118 = m75 := by rw [ws118,FourthWindow.lowers,low117,step118]

def ws119 : List Nat := 854769496 :: ws118
private theorem step119 : FourthWindow.lowerNext 1417710524 75 854769496 m75 = m75 := by decide +kernel
theorem low119 : FourthWindow.lowers 1417710524 75 ws119 = m75 := by rw [ws119,FourthWindow.lowers,low118,step119]

def ws120 : List Nat := 875272801 :: ws119
private theorem step120 : FourthWindow.lowerNext 1417710524 75 875272801 m75 = m75 := by decide +kernel
theorem low120 : FourthWindow.lowers 1417710524 75 ws120 = m75 := by rw [ws120,FourthWindow.lowers,low119,step120]

end FourthWindowInputs
end

section
namespace FourthWindowInputs

def ws121 : List Nat := 906716613 :: ws120
private theorem step121 : FourthWindow.lowerNext 1417710524 75 906716613 m75 = m75 := by decide +kernel
theorem low121 : FourthWindow.lowers 1417710524 75 ws121 = m75 := by rw [ws121,FourthWindow.lowers,low120,step121]

def ws122 : List Nat := 949950439 :: ws121
private theorem step122 : FourthWindow.lowerNext 1417710524 75 949950439 m75 = m75 := by decide +kernel
theorem low122 : FourthWindow.lowers 1417710524 75 ws122 = m75 := by rw [ws122,FourthWindow.lowers,low121,step122]

def ws123 : List Nat := 1006145595 :: ws122
private theorem step123 : FourthWindow.lowerNext 1417710524 75 1006145595 m75 = m75 := by decide +kernel
theorem low123 : FourthWindow.lowers 1417710524 75 ws123 = m75 := by rw [ws123,FourthWindow.lowers,low122,step123]

def ws124 : List Nat := 1052867449 :: ws123
private theorem step124 : FourthWindow.lowerNext 1417710524 75 1052867449 m75 = m75 := by decide +kernel
theorem low124 : FourthWindow.lowers 1417710524 75 ws124 = m75 := by rw [ws124,FourthWindow.lowers,low123,step124]

def ws125 : List Nat := 1113536148 :: ws124
private theorem step125 : FourthWindow.lowerNext 1417710524 75 1113536148 m75 = m75 := by decide +kernel
theorem low125 : FourthWindow.lowers 1417710524 75 ws125 = m75 := by rw [ws125,FourthWindow.lowers,low124,step125]

def ws126 : List Nat := 1163928766 :: ws125
private theorem step126 : FourthWindow.lowerNext 1417710524 75 1163928766 m75 = m75 := by decide +kernel
theorem low126 : FourthWindow.lowers 1417710524 75 ws126 = m75 := by rw [ws126,FourthWindow.lowers,low125,step126]

def ws127 : List Nat := 1202831123 :: ws126
private theorem step127 : FourthWindow.lowerNext 1417710524 75 1202831123 m75 = m75 := by decide +kernel
theorem low127 : FourthWindow.lowers 1417710524 75 ws127 = m75 := by rw [ws127,FourthWindow.lowers,low126,step127]

def ws128 : List Nat := 1242700611 :: ws127
private theorem step128 : FourthWindow.lowerNext 1417710524 75 1242700611 m75 = m75 := by decide +kernel
theorem low128 : FourthWindow.lowers 1417710524 75 ws128 = m75 := by rw [ws128,FourthWindow.lowers,low127,step128]

def ws129 : List Nat := 1269825410 :: ws128
private theorem step129 : FourthWindow.lowerNext 1417710524 75 1269825410 m75 = m75 := by decide +kernel
theorem low129 : FourthWindow.lowers 1417710524 75 ws129 = m75 := by rw [ws129,FourthWindow.lowers,low128,step129]

def ws130 : List Nat := 1325404700 :: ws129
private theorem step130 : FourthWindow.lowerNext 1417710524 75 1325404700 m75 = m75 := by decide +kernel
theorem low130 : FourthWindow.lowers 1417710524 75 ws130 = m75 := by rw [ws130,FourthWindow.lowers,low129,step130]

def ws131 : List Nat := 1368271485 :: ws130
private theorem step131 : FourthWindow.lowerNext 1417710524 75 1368271485 m75 = m75 := by decide +kernel
theorem low131 : FourthWindow.lowers 1417710524 75 ws131 = m75 := by rw [ws131,FourthWindow.lowers,low130,step131]

def ws132 : List Nat := 1397421386 :: ws131
private theorem step132 : FourthWindow.lowerNext 1417710524 75 1397421386 m75 = m75 := by decide +kernel
theorem low132 : FourthWindow.lowers 1417710524 75 ws132 = m75 := by rw [ws132,FourthWindow.lowers,low131,step132]

end FourthWindowInputs
end

section
namespace FourthQuotientCount
open Finset

def Reach (w : ℕ → ℕ) (P : Finset ℕ) (k q : ℕ) :=
  ∃ s ⊆ P, s.card = k ∧ ∑ i ∈ s, w i = q

theorem sum_scale (P : Finset ℕ) (ok : ∀ p ∈ P, p^4 = 240*(p^4/240)+1) :
    (∑ p ∈ P, p^4) = 240*(∑ p ∈ P, p^4/240)+P.card := by
  calc
    _ = ∑ p ∈ P, (240*(p^4/240)+1) := Finset.sum_congr rfl ok
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp

theorem reflect_sum {P : Finset ℕ} {k q : ℕ} (ok : ∀ p ∈ P, p^4 = 240*(p^4/240)+1) :
    (∃ s ⊆ P, s.card = k ∧ (∑ p ∈ s, p^4) = 240*q+k) ↔ Reach (fun p => p^4/240) P k q := by
  constructor
  · rintro ⟨s,hs,hk,hw⟩
    have t := sum_scale s (fun p h => ok p (hs h))
    refine ⟨s,hs,hk,?_⟩
    change (∑ p ∈ s, p^4/240) = q
    omega
  · rintro ⟨s,hs,hk,hw⟩
    have t := sum_scale s (fun p h => ok p (hs h))
    change (∑ p ∈ s,p^4/240) = q at hw
    exact ⟨s,hs,hk,by omega⟩

theorem reach_step {w : ℕ → ℕ} {P : Finset ℕ} {p k q : ℕ} (fresh : p ∉ P) :
    Reach w (insert p P) (k+1) q ↔ Reach w P (k+1) q ∨ (w p ≤ q ∧ Reach w P k (q-w p)) := by
  constructor
  · rintro ⟨s,hs,hk,hw⟩
    by_cases hp : p ∈ s
    · right
      have wt := Finset.add_sum_erase s w hp
      constructor
      · omega
      · refine ⟨s.erase p, ?_, ?_, ?_⟩
        · intro i hi
          obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
          exact (Finset.mem_insert.mp (hs mem)).resolve_left ne
        · rw [Finset.card_erase_of_mem hp,hk]; omega
        · omega
    · left
      refine ⟨s, ?_, hk, hw⟩
      intro i hi
      rcases Finset.mem_insert.mp (hs hi) with eq | mem
      · exact (hp (eq ▸ hi)).elim
      · exact mem
  · rintro (⟨s,hs,hk,hw⟩ | ⟨le,s,hs,hk,hw⟩)
    · exact ⟨s, hs.trans (Finset.subset_insert _ _), hk, hw⟩
    · have no : p ∉ s := fun h => fresh (hs h)
      refine ⟨insert p s, Finset.insert_subset_insert p hs, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem no,hk]
      · rw [Finset.sum_insert no,hw]; omega

theorem empty_card {w : ℕ → ℕ} {P : Finset ℕ} {q : ℕ} : Reach w P 0 q ↔ q=0 := by
  constructor
  · rintro ⟨s,_,hk,hw⟩
    have hz : s=∅ := Finset.card_eq_zero.mp hk
    simpa [hz] using hw.symm
  · rintro rfl
    exact ⟨∅, by simp, by simp, by simp⟩

end FourthQuotientCount
namespace FourthQuotientCount
open Finset

def lookup (table : List ℕ) (k : ℕ) := table[k]?.getD 0

def trim (v cap : ℕ) : ℕ := if v.log2 ≤ cap then v else v % (1 <<< (cap+1))

theorem trim_bit (v cap q : ℕ) (le : q ≤ cap) : (trim v cap).testBit q = v.testBit q := by
  unfold trim
  split
  · rfl
  · simp [Nat.one_shiftLeft, Nat.testBit_mod_two_pow, show q < cap+1 by omega]

def newCell (cap d : ℕ) (old : List ℕ) : ℕ → ℕ
  | 0 => lookup old 0
  | k+1 => if d ≤ cap then lookup old (k+1) ||| ((trim (lookup old k) (cap-d)) <<< d)
            else lookup old (k+1)

def advance (C H d : ℕ) (old : List ℕ) : List ℕ :=
  (List.range (C+1)).map (newCell H d old)

def ExactRows (w : ℕ → ℕ) (P : Finset ℕ) (C H : ℕ) (old : List ℕ) : Prop :=
  ∀ k q, k ≤ C → q ≤ H → ((lookup old k).testBit q = true ↔ Reach w P k q)

theorem start_exact (w : ℕ → ℕ) (C H : ℕ) : ExactRows w ∅ C H [1] := by
  intro k q _ _
  cases k with
  | zero => simp [lookup,empty_card,Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ k =>
    simp only [lookup, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none,
      Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨s,sub,sz,_⟩
    have eq := Finset.subset_empty.mp sub
    simp [eq] at sz

theorem advance_exact {w : ℕ → ℕ} {P : Finset ℕ} {C H p : ℕ} {old : List ℕ}
    (prev : ExactRows w P C H old) (fresh : p ∉ P) :
    ExactRows w (insert p P) C H (advance C H (w p) old) := by
  intro k q cardBound qBound
  have idx : k < C+1 := by omega
  have get : lookup (advance C H (w p) old) k = newCell H (w p) old k := by
    simp [advance, lookup, List.getElem?_range idx]
  rw [get]
  cases k with
  | zero =>
    change ((lookup old 0).testBit q = true ↔ _)
    rw [prev 0 q (Nat.zero_le _) qBound,empty_card,empty_card]
  | succ k =>
    rw [reach_step fresh]
    by_cases fits : w p ≤ H
    · simp only [newCell, if_pos fits, Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq]
      rw [prev (k+1) q cardBound qBound]
      by_cases reached : w p ≤ q
      · have smaller : q-w p ≤ H-w p := by omega
        rw [trim_bit _ _ _ smaller,prev k (q-w p) (by omega) (by omega)]
      · simp [reached]
    · have under : ¬ w p ≤ q := by omega
      simp [newCell, fits, under, prev (k+1) q cardBound qBound]

/-- Force each quotient bitmap to a numeral before reusing it in several rows. -/
def strictRows {α : Type} : List ℕ → (List ℕ → α) → α
  | [], done => done []
  | v::tail, done => match v with
    | 0 => strictRows tail (fun rest => done (0::rest))
    | pred+1 => strictRows tail (fun rest => done ((pred+1)::rest))

theorem strictRows_eq {α : Type} (values : List ℕ) (done : List ℕ → α) : strictRows values done = done values := by
  induction values generalizing done with
  | nil => rfl
  | cons v tail ih => cases v <;> simp only [strictRows,ih]

def tables (w : ℕ → ℕ) (C H : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n+1 => strictRows (tables w C H n) (advance C H (w n))

theorem tables_exact (w : ℕ → ℕ) (C H n : ℕ) : ExactRows w (range n) C H (tables w C H n) := by
  induction n with
  | zero => simpa [tables] using start_exact w C H
  | succ n ih =>
    rw [Finset.range_add_one,tables,strictRows_eq]
    exact advance_exact ih (by simp)

def fullMask (v lo hi : ℕ) : Bool := decide ((v >>> lo) % (1 <<< (hi+1-lo)) = (1 <<< (hi+1-lo))-1)

theorem fullMask_sound {v lo hi : ℕ} (check : fullMask v lo hi = true) :
    ∀ q, lo ≤ q → q ≤ hi → v.testBit q = true := by
  intro q h₁ h₂
  have m := of_decide_eq_true check
  simp only [Nat.one_shiftLeft] at m
  have bit := congrArg (fun x : ℕ => x.testBit (q-lo)) m
  have lt : q-lo < hi+1-lo := by omega
  have eq : lo+(q-lo)=q := by omega
  simpa [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,lt,eq] using bit

end FourthQuotientCount
namespace FourthQuotientCount.DAG
open Finset

structure Band where
  n : ℕ
  k : ℕ
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

def empty : Band := ⟨0,0,1,0⟩

def Good (w : ℕ → ℕ) (b : Band) : Prop :=
  ∀ q, b.lo ≤ q → q ≤ b.hi → Reach w (range b.n) b.k q

theorem empty_good (w : ℕ → ℕ) : Good w empty := by
  intro q lhs rhs
  change 1 ≤ q at lhs
  change q ≤ 0 at rhs
  omega

def move (w : ℕ → ℕ) (b : Band) (n : ℕ) : Band :=
  if b.n < n then ⟨n,b.k+1,b.lo+w (n-1),b.hi+w (n-1)⟩ else empty

theorem move_good {w : ℕ → ℕ} {b : Band} (h : Good w b) (n : ℕ) : Good w (move w b n) := by
  unfold move
  split
  · rename_i ht
    intro q hq htop
    change b.lo+w (n-1) ≤ q at hq
    change q ≤ b.hi+w (n-1) at htop
    change Reach w (range n) (b.k+1) q
    obtain ⟨s,sub,card,sum⟩ := h (q-w (n-1)) (by omega) (by omega)
    have no : n-1 ∉ s := fun hp => by have := Finset.mem_range.mp (sub hp); omega
    refine ⟨insert (n-1) s, ?_, by rw [Finset.card_insert_of_notMem no,card], ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with eq | old
      · exact Finset.mem_range.mpr (by omega)
      · apply Finset.mem_range.mpr
        have := Finset.mem_range.mp (sub old)
        omega
    · rw [Finset.sum_insert no,sum]; omega
  · exact empty_good w

def flip (w : ℕ → ℕ) (b : Band) : Band :=
  let total := ∑ i ∈ range b.n, w i
  if b.lo ≤ b.hi ∧ b.hi ≤ total then ⟨b.n,b.n-b.k,total-b.hi,total-b.lo⟩ else empty

theorem flip_good {w : ℕ → ℕ} {b : Band} (h : Good w b) : Good w (flip w b) := by
  dsimp only [flip]
  split
  · rename_i ok
    intro q hq htop
    let total := ∑ i ∈ range b.n, w i
    change total-b.hi ≤ q at hq
    change q ≤ total-b.lo at htop
    change b.lo ≤ b.hi ∧ b.hi ≤ total at ok
    obtain ⟨s,sub,card,wt⟩ := h (total-q) (by omega) (by omega)
    have hs := Finset.sum_sdiff (f := w) sub
    change (∑ i ∈ range b.n \ s, w i) + (∑ i ∈ s, w i) = total at hs
    refine ⟨range b.n \ s, Finset.sdiff_subset, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset sub,Finset.card_range,card]
    · omega
  · exact empty_good w

def join (a b : Band) : Band :=
  if a.k=b.k ∧ a.lo≤a.hi ∧ b.lo≤b.hi ∧ a.lo≤b.hi+1 ∧ b.lo≤a.hi+1 then
    ⟨max a.n b.n,a.k,min a.lo b.lo,max a.hi b.hi⟩ else empty

theorem on_larger_prefix {w : ℕ → ℕ} {i j k q : ℕ} (smaller : i ≤ j)
    (h : Reach w (range i) k q) : Reach w (range j) k q := by
  obtain ⟨s,sub,card,sum⟩ := h
  exact ⟨s,sub.trans (Finset.range_mono smaller),card,sum⟩

theorem join_good {w : ℕ → ℕ} {a b : Band} (ha : Good w a) (hb : Good w b) : Good w (join a b) := by
  unfold join
  split
  · rename_i ok
    intro q hq ht
    change min a.lo b.lo ≤ q at hq
    change q ≤ max a.hi b.hi at ht
    change Reach w (range (max a.n b.n)) a.k q
    by_cases left : a.lo ≤ q ∧ q ≤ a.hi
    · exact on_larger_prefix (le_max_left _ _) (ha q left.1 left.2)
    · rw [ok.1]
      exact on_larger_prefix (le_max_right _ _) (hb q (by omega) (by omega))
  · exact empty_good w

inductive Op where
  | e (i : ℕ)
  | t (i n : ℕ)
  | f (i : ℕ)
  | u (i j : ℕ)

def findBand (a : Array Band) (i : ℕ) : Band := a[i]?.getD empty

def ArrayGood (w : ℕ → ℕ) (a : Array Band) := ∀ b ∈ a, Good w b

theorem find_good {w : ℕ → ℕ} {a : Array Band} (valid : ArrayGood w a) (i : ℕ) :
    Good w (findBand a i) := by
  cases eq : a[i]? with
  | none => simpa [findBand,eq] using empty_good w
  | some b => simpa [findBand,eq] using valid b (Array.mem_of_getElem? eq)

def perform (w : ℕ → ℕ) (seeds memo : Array Band) : Op → Band
  | .e i => findBand seeds i
  | .t i n => move w (findBand memo i) n
  | .f i => flip w (findBand memo i)
  | .u i j => join (findBand memo i) (findBand memo j)

theorem perform_good {w : ℕ → ℕ} {seeds memo : Array Band}
    (hs : ArrayGood w seeds) (hm : ArrayGood w memo) (op : Op) : Good w (perform w seeds memo op) := by
  cases op with
  | e i => exact find_good hs i
  | t i n => exact move_good (find_good hm i) n
  | f i => exact flip_good (find_good hm i)
  | u i j => exact join_good (find_good hm i) (find_good hm j)

def replay (w : ℕ → ℕ) (seeds : Array Band) (ops : List Op) (memo : Array Band) :=
  ops.foldl (fun m op => m.push (perform w seeds m op)) memo

theorem replay_good {w : ℕ → ℕ} {seeds : Array Band} (hs : ArrayGood w seeds) (ops : List Op)
    {memo : Array Band} (hm : ArrayGood w memo) : ArrayGood w (replay w seeds ops memo) := by
  induction ops generalizing memo with
  | nil => exact hm
  | cons op rest ih =>
    apply ih
    intro b hb
    rcases Array.mem_push.mp hb with old | rfl
    · exact hm b old
    · exact perform_good hs hm op

end FourthQuotientCount.DAG
namespace FourthQuotientCount.DAG
open Finset

structure Window where
  k : ℕ
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

def testWindow (C H : ℕ) (table : List ℕ) (win : Window) :=
  decide (win.k ≤ C ∧ win.hi ≤ H) && fullMask (lookup table win.k) win.lo win.hi

def checkLeaves (w : ℕ → ℕ) (C H : ℕ) : ℕ → List ℕ → List (List Window) → Bool
  | _, _, [] => true
  | n, table, group :: tail => strictRows table fun table => group.all (testWindow C H table) &&
      checkLeaves w C H (n+1) (advance C H (w n) table) tail

def leafBands : ℕ → List (List Window) → List Band
  | _, [] => []
  | n, group::tail => group.map (fun v => ⟨n,v.k,v.lo,v.hi⟩) ++ leafBands (n+1) tail

theorem locally_checked {w : ℕ → ℕ} {C H n : ℕ} {table : List ℕ}
    (sound : ExactRows w (range n) C H table) (win : Window) (ok : testWindow C H table win = true) :
    Good w ⟨n,win.k,win.lo,win.hi⟩ := by
  simp only [testWindow,Bool.and_eq_true,decide_eq_true_eq] at ok
  intro q left right
  exact (sound win.k q ok.1.1 (right.trans ok.1.2)).mp (fullMask_sound ok.2 q left right)

theorem checked_leaves {w : ℕ → ℕ} {C H : ℕ} (groups : List (List Window))
    {n : ℕ} {table : List ℕ} (sound : ExactRows w (range n) C H table)
    (check : checkLeaves w C H n table groups = true) : ∀ b ∈ leafBands n groups, Good w b := by
  induction groups generalizing n table with
  | nil => simp [leafBands]
  | cons group rest ih =>
    simp only [checkLeaves,strictRows_eq,Bool.and_eq_true] at check
    intro b hb
    rw [leafBands,List.mem_append] at hb
    rcases hb with member | member
    · obtain ⟨win, hwin, rfl⟩ := List.mem_map.mp member
      exact locally_checked sound win (List.all_eq_true.mp check.1 win hwin)
    · have hnew : ExactRows w (range (n+1)) C H (advance C H (w n) table) := by
        rw [Finset.range_add_one]
        exact advance_exact sound (by simp)
      exact ih hnew check.2 b member

theorem from_start {w : ℕ → ℕ} {C H : ℕ} {groups : List (List Window)}
    (ok : checkLeaves w C H 0 [1] groups = true) : ∀ b ∈ leafBands 0 groups, Good w b :=
  checked_leaves groups (by simpa using start_exact w C H) ok

end FourthQuotientCount.DAG
end

section
namespace FourthTally
open Finset

set_option maxRecDepth 3000 in
theorem by_residue (P : ℕ → Prop) (B : ℕ) [DecidablePred P] :
    {m | m ≤ B ∧ P m}.ncard =
    ∑ r ∈ Finset.range 240,
      ((Finset.range (B / 240 + 1)).filter (fun q => 240*q+r ≤ B ∧ P (240*q+r))).card := by
  classical
  let L := (Finset.range (B+1)).filter P
  let Q (r : ℕ) := (Finset.range (B/240+1)).filter (fun q => 240*q+r ≤ B ∧ P (240*q+r))
  have eqL : {m | m ≤ B ∧ P m} = (↑L : Set ℕ) := by
    ext m
    change (m ≤ B ∧ P m) ↔ m ∈ (Finset.range (B+1)).filter P
    rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  rw [eqL, Set.ncard_coe_finset]
  change L.card = ∑ r ∈ Finset.range 240, (Q r).card
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun m _ => ⟨m%240,m/240⟩) ?_ ?_ ?_
  · intro m hm
    simp only [L, Finset.mem_filter, Finset.mem_range] at hm
    simp only [Finset.mem_sigma, Q, Finset.mem_filter, Finset.mem_range]
    have hx : 240*(m/240)+m%240=m := by omega
    rw [hx]
    exact ⟨by omega, by omega, by omega, hm.2⟩
  · intro a ha b hb eq
    have f := congrArg Sigma.fst eq
    have s := congrArg (fun t : (Σ _ : ℕ, ℕ) => t.2) eq
    change a%240=b%240 at f
    change a/240=b/240 at s
    omega
  · rintro ⟨r,q⟩ h
    simp only [Finset.mem_sigma, Q, Finset.mem_filter, Finset.mem_range] at h
    refine ⟨240*q+r, ?_, ?_⟩
    · simp only [L, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega,h.2.2.2⟩
    · have hr : (240*q+r)%240=r := by omega
      have hq : (240*q+r)/240=q := by omega
      simp [hr,hq]

/-- Count the low `2^h` bits. Full and empty blocks do not need further subdivision. -/
def blockCount : ℕ → ℕ → ℕ
  | 0, x => if x.testBit 0 then 1 else 0
  | h+1, x =>
    if x = 0 then 0 else if x = 2^(2^(h+1))-1 then 2^(h+1)
    else blockCount h (x % 2^(2^h)) + blockCount h (x >>> (2^h))

theorem blockCount_spec (h x : ℕ) :
    blockCount h x = ∑ q ∈ Finset.range (2^h), (if x.testBit q then 1 else 0 : ℕ) := by
  induction h generalizing x with
  | zero => rw [blockCount, pow_zero, Finset.sum_range_one]
  | succ h ih =>
    by_cases z : x = 0
    · subst x
      simp [blockCount]
    by_cases ones : x = 2^(2^(h+1))-1
    · rw [blockCount, if_neg z, if_pos ones, ones]
      symm
      calc
        _ = ∑ _q ∈ Finset.range (2^(h+1)), 1 := by
          apply Finset.sum_congr rfl
          intro q hq
          simp [Nat.testBit_two_pow_sub_one, Finset.mem_range.mp hq]
        _ = _ := by simp
    · rw [blockCount,if_neg z,if_neg ones,ih,ih]
      conv_rhs => rw [pow_succ, Nat.mul_two, Finset.sum_range_add]
      congr 1
      · apply Finset.sum_congr rfl
        intro q hq
        simp [Nat.testBit_mod_two_pow, Finset.mem_range.mp hq]
      · apply Finset.sum_congr rfl
        intro q hq
        simp [Nat.testBit_shiftRight]


end FourthTally
end

section
namespace FourthPop
open Finset

def recMask : ℕ → ℕ
  | 0 => 0
  | n+1 => 4294967296 * recMask n + 1

def digitCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => digitCount n (x >>> 32) + if x.testBit 0 then 1 else 0

def fastMask (n : ℕ) : ℕ := ((1 <<< (32*n))-1) / 4294967295

theorem recMask_id (n : ℕ) : 4294967295 * recMask n + 1 = 4294967296 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [recMask, pow_succ, ← ih]; omega

theorem fastMask_eq (n : ℕ) : fastMask n = recMask n := by
  have p : (2:ℕ)^(32*n) = 4294967296^n := by rw [pow_mul]; rfl
  rw [fastMask,Nat.shiftLeft_eq,one_mul,p,← recMask_id]
  omega

theorem digitCount_le (n x : ℕ) : digitCount n x ≤ n := by
  induction n generalizing x with
  | zero => simp [digitCount]
  | succ n ih => have bound := ih (x>>>32); rw [digitCount]; split <;> omega

set_option maxRecDepth 3000 in
theorem column (n x : ℕ) (lim : n < 4294967295) :
    (x &&& recMask n) % 4294967295 = digitCount n x := by
  induction n generalizing x with
  | zero => simp [digitCount,recMask]
  | succ n ih =>
    let q := (x >>> 32) &&& recMask n
    let d := if x.testBit 0 then 1 else 0
    have mod0 : (x &&& recMask (n+1))%2^32 = d := by
      rw [Nat.and_mod_two_pow]
      have h : recMask (n+1) % 2^32 = 1 := by rw [recMask]; change (4294967296*recMask n+1)%4294967296=1; omega
      rw [h,Nat.and_one_is_mod]
      dsimp [d]; rw [Nat.testBit_zero]; split <;> simp_all
    have div0 : (x &&& recMask (n+1))/2^32 = q := by
      rw [Nat.and_div_two_pow]
      have h : recMask (n+1) / 2^32 = recMask n := by rw [recMask]; change (4294967296*recMask n+1)/4294967296=recMask n; omega
      rw [h,← Nat.shiftRight_eq_div_pow]
    have decomp := Nat.div_add_mod (x &&& recMask (n+1)) (2^32)
    rw [mod0,div0] at decomp
    have equiv : (x &&& recMask (n+1)) % 4294967295 = (q+d)%4294967295 := by
      have repr : (x &&& recMask (n+1)) = q+d+4294967295*q := by omega
      rw [repr,Nat.add_mul_mod_self_left]
    have iq : q%4294967295 = digitCount n (x>>>32) := ih _ (by omega)
    have dl : d ≤ 1 := by dsimp [d]; split <;> omega
    have dsmall : d%4294967295 = d := Nat.mod_eq_of_lt (by omega)
    have val := digitCount_le n (x>>>32)
    rw [equiv,Nat.add_mod,iq,dsmall,Nat.mod_eq_of_lt (by omega)]
    rfl

def fastCount (n x : ℕ) : ℕ :=
  let mask := fastMask n
  ∑ i ∈ Finset.range 32, ((x >>> i) &&& mask) % 4294967295

theorem digitSum (n x : ℕ) :
    ∑ i ∈ Finset.range 32, digitCount n (x >>> i) =
    ∑ j ∈ Finset.range (32*n), (if x.testBit j then 1 else 0 : ℕ) := by
  induction n generalizing x with
  | zero => simp [digitCount]
  | succ n ih =>
    have s (i : ℕ) : (x>>>i)>>>32 = (x>>>32)>>>i := by rw [← Nat.shiftRight_add,← Nat.shiftRight_add,Nat.add_comm i 32]
    simp only [digitCount,s,Finset.sum_add_distrib, Nat.testBit_shiftRight,Nat.add_zero,ih]
    have size : 32*(n+1)=32+32*n := by omega
    rw [size, Finset.sum_range_add, Nat.add_comm]

theorem fastCount_spec (n x : ℕ) (lim : n < 4294967295) :
    fastCount n x = ∑ q ∈ Finset.range (32*n), (if x.testBit q then 1 else 0 : ℕ) := by
  simp only [fastCount,fastMask_eq,column n _ lim]
  exact digitSum n x


end FourthPop
end

section
namespace FourthRep
open Finset
open Finset

abbrev B : ℕ := 340250525752

def primes (n : ℕ) : Finset ℕ := (range n).filter (fun p => 7 ≤ p ∧ p.Prime)
def offsets : Finset ℕ := {0,16,81,97,625,641,706,722}
def weight (p : ℕ) : ℕ := p^4/240

def BRep (m : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime) ∧ m = ∑ p ∈ s, p^4

def Reach (k q : ℕ) : Prop :=
  ∃ s ⊆ primes 764, s.card=k ∧ (∑ p ∈ s, weight p) = q

theorem minimum_sum (A T : Finset ℕ) (w : ℕ → ℕ) (cap : ℕ)
    (left : ∀ a ∈ A, w a ≤ cap) (right : ∀ t ∈ T \ A, cap ≤ w t)
    (card : A.card ≤ T.card) : (∑ a ∈ A, w a) ≤ ∑ t ∈ T, w t := by
  have ac := card_sdiff_add_card_inter A T
  have tc := card_sdiff_add_card_inter T A
  rw [inter_comm T A] at tc
  have diff : (A\T).card ≤ (T\A).card := by omega
  have l : (∑ a ∈ A\T, w a) ≤ (A\T).card * cap := by
    calc
      _ ≤ ∑ _a ∈ A\T, cap := sum_le_sum (fun a ha => left a (mem_sdiff.mp ha).1)
      _ = _ := by simp
  have r : (T\A).card * cap ≤ ∑ t ∈ T\A, w t := by
    calc
      _ = ∑ _t ∈ T\A, cap := by simp
      _ ≤ _ := sum_le_sum right
  have a := sum_sdiff (f:=w) (inter_subset_left (s₁:=A) (s₂:=T))
  have t := sum_sdiff (f:=w) (inter_subset_left (s₁:=T) (s₂:=A))
  rw [sdiff_inter_self_left] at a t
  rw [inter_comm T A] at t
  have dc := Nat.mul_le_mul_right cap diff
  omega

def countVal (p : ℕ) := if 7 ≤ p ∧ p.Prime then 1 else 0
def powVal (p : ℕ) := if 7 ≤ p ∧ p.Prime then p^4 else 0


theorem chunk0 : (∑ i ∈ range 16, countVal (0+i))=3 ∧ (∑ i ∈ range 16, powVal (0+i))=45603 := by decide +kernel

theorem front16 : (∑ i ∈ range 16, countVal i)=3 ∧ (∑ i ∈ range 16, powVal i)=45603 := by simpa using chunk0

theorem chunk16 : (∑ i ∈ range 16, countVal (16+i))=5 ∧ (∑ i ∈ range 16, powVal (16+i))=2124485 := by decide +kernel

theorem front32 : (∑ i ∈ range 32, countVal i)=8 ∧ (∑ i ∈ range 32, powVal i)=2170088 := by
  change (∑ i ∈ range (16+16), countVal i)=8 ∧ (∑ i ∈ range (16+16), powVal i)=2170088
  rw [sum_range_add,sum_range_add,front16.1,front16.2,chunk16.1,chunk16.2]
  decide

theorem chunk32 : (∑ i ∈ range 16, countVal (32+i))=4 ∧ (∑ i ∈ range 16, powVal (32+i))=12998404 := by decide +kernel

theorem front48 : (∑ i ∈ range 48, countVal i)=12 ∧ (∑ i ∈ range 48, powVal i)=15168492 := by
  change (∑ i ∈ range (32+16), countVal i)=12 ∧ (∑ i ∈ range (32+16), powVal i)=15168492
  rw [sum_range_add,sum_range_add,front32.1,front32.2,chunk32.1,chunk32.2]
  decide

theorem chunk48 : (∑ i ∈ range 16, countVal (48+i))=3 ∧ (∑ i ∈ range 16, powVal (48+i))=33853683 := by decide +kernel

theorem front64 : (∑ i ∈ range 64, countVal i)=15 ∧ (∑ i ∈ range 64, powVal i)=49022175 := by
  change (∑ i ∈ range (48+16), countVal i)=15 ∧ (∑ i ∈ range (48+16), powVal i)=49022175
  rw [sum_range_add,sum_range_add,front48.1,front48.2,chunk48.1,chunk48.2]
  decide

theorem chunk64 : (∑ i ∈ range 16, countVal (64+i))=4 ∧ (∑ i ∈ range 16, powVal (64+i))=112911124 := by decide +kernel

theorem front80 : (∑ i ∈ range 80, countVal i)=19 ∧ (∑ i ∈ range 80, powVal i)=161933299 := by
  change (∑ i ∈ range (64+16), countVal i)=19 ∧ (∑ i ∈ range (64+16), powVal i)=161933299
  rw [sum_range_add,sum_range_add,front64.1,front64.2,chunk64.1,chunk64.2]
  decide

theorem chunk80 : (∑ i ∈ range 16, countVal (80+i))=2 ∧ (∑ i ∈ range 16, powVal (80+i))=110200562 := by decide +kernel

theorem front96 : (∑ i ∈ range 96, countVal i)=21 ∧ (∑ i ∈ range 96, powVal i)=272133861 := by
  change (∑ i ∈ range (80+16), countVal i)=21 ∧ (∑ i ∈ range (80+16), powVal i)=272133861
  rw [sum_range_add,sum_range_add,front80.1,front80.2,chunk80.1,chunk80.2]
  decide

theorem chunk96 : (∑ i ∈ range 16, countVal (96+i))=5 ∧ (∑ i ∈ range 16, powVal (96+i))=577378325 := by decide +kernel

theorem front112 : (∑ i ∈ range 112, countVal i)=26 ∧ (∑ i ∈ range 112, powVal i)=849512186 := by
  change (∑ i ∈ range (96+16), countVal i)=26 ∧ (∑ i ∈ range (96+16), powVal i)=849512186
  rw [sum_range_add,sum_range_add,front96.1,front96.2,chunk96.1,chunk96.2]
  decide

theorem chunk112 : (∑ i ∈ range 16, countVal (112+i))=2 ∧ (∑ i ∈ range 16, powVal (112+i))=423192002 := by decide +kernel


end FourthRep
end

section
namespace FourthRep
open Finset
theorem front128 : (∑ i ∈ range 128, countVal i)=28 ∧ (∑ i ∈ range 128, powVal i)=1272704188 := by
  change (∑ i ∈ range (112+16), countVal i)=28 ∧ (∑ i ∈ range (112+16), powVal i)=1272704188
  rw [sum_range_add,sum_range_add,front112.1,front112.2,chunk112.1,chunk112.2]
  decide

theorem chunk128 : (∑ i ∈ range 16, countVal (128+i))=3 ∧ (∑ i ∈ range 16, powVal (128+i))=1020076323 := by decide +kernel

theorem front144 : (∑ i ∈ range 144, countVal i)=31 ∧ (∑ i ∈ range 144, powVal i)=2292780511 := by
  change (∑ i ∈ range (128+16), countVal i)=31 ∧ (∑ i ∈ range (128+16), powVal i)=2292780511
  rw [sum_range_add,sum_range_add,front128.1,front128.2,chunk128.1,chunk128.2]
  decide

theorem chunk144 : (∑ i ∈ range 16, countVal (144+i))=3 ∧ (∑ i ∈ range 16, powVal (144+i))=1620343203 := by decide +kernel

theorem front160 : (∑ i ∈ range 160, countVal i)=34 ∧ (∑ i ∈ range 160, powVal i)=3913123714 := by
  change (∑ i ∈ range (144+16), countVal i)=34 ∧ (∑ i ∈ range (144+16), powVal i)=3913123714
  rw [sum_range_add,sum_range_add,front144.1,front144.2,chunk144.1,chunk144.2]
  decide

theorem chunk160 : (∑ i ∈ range 16, countVal (160+i))=3 ∧ (∑ i ∈ range 16, powVal (160+i))=2379453123 := by decide +kernel

theorem front176 : (∑ i ∈ range 176, countVal i)=37 ∧ (∑ i ∈ range 176, powVal i)=6292576837 := by
  change (∑ i ∈ range (160+16), countVal i)=37 ∧ (∑ i ∈ range (160+16), powVal i)=6292576837
  rw [sum_range_add,sum_range_add,front160.1,front160.2,chunk160.1,chunk160.2]
  decide

theorem chunk176 : (∑ i ∈ range 16, countVal (176+i))=3 ∧ (∑ i ∈ range 16, powVal (176+i))=3430772163 := by decide +kernel

theorem front192 : (∑ i ∈ range 192, countVal i)=40 ∧ (∑ i ∈ range 192, powVal i)=9723349000 := by
  change (∑ i ∈ range (176+16), countVal i)=40 ∧ (∑ i ∈ range (176+16), powVal i)=9723349000
  rw [sum_range_add,sum_range_add,front176.1,front176.2,chunk176.1,chunk176.2]
  decide

theorem chunk192 : (∑ i ∈ range 16, countVal (192+i))=3 ∧ (∑ i ∈ range 16, powVal (192+i))=4461865683 := by decide +kernel

theorem front208 : (∑ i ∈ range 208, countVal i)=43 ∧ (∑ i ∈ range 208, powVal i)=14185214683 := by
  change (∑ i ∈ range (192+16), countVal i)=43 ∧ (∑ i ∈ range (192+16), powVal i)=14185214683
  rw [sum_range_add,sum_range_add,front192.1,front192.2,chunk192.1,chunk192.2]
  decide

theorem chunk208 : (∑ i ∈ range 16, countVal (208+i))=2 ∧ (∑ i ∈ range 16, powVal (208+i))=4455092882 := by decide +kernel

theorem front224 : (∑ i ∈ range 224, countVal i)=45 ∧ (∑ i ∈ range 224, powVal i)=18640307565 := by
  change (∑ i ∈ range (208+16), countVal i)=45 ∧ (∑ i ∈ range (208+16), powVal i)=18640307565
  rw [sum_range_add,sum_range_add,front208.1,front208.2,chunk208.1,chunk208.2]
  decide

theorem chunk224 : (∑ i ∈ range 16, countVal (224+i))=4 ∧ (∑ i ∈ range 16, powVal (224+i))=11615400484 := by decide +kernel

theorem front240 : (∑ i ∈ range 240, countVal i)=49 ∧ (∑ i ∈ range 240, powVal i)=30255708049 := by
  change (∑ i ∈ range (224+16), countVal i)=49 ∧ (∑ i ∈ range (224+16), powVal i)=30255708049
  rw [sum_range_add,sum_range_add,front224.1,front224.2,chunk224.1,chunk224.2]
  decide

theorem chunk240 : (∑ i ∈ range 16, countVal (240+i))=2 ∧ (∑ i ∈ range 16, powVal (240+i))=7342528562 := by decide +kernel


end FourthRep
end

section
namespace FourthRep
open Finset
theorem front256 : (∑ i ∈ range 256, countVal i)=51 ∧ (∑ i ∈ range 256, powVal i)=37598236611 := by
  change (∑ i ∈ range (240+16), countVal i)=51 ∧ (∑ i ∈ range (240+16), powVal i)=37598236611
  rw [sum_range_add,sum_range_add,front240.1,front240.2,chunk240.1,chunk240.2]
  decide

theorem chunk256 : (∑ i ∈ range 16, countVal (256+i))=4 ∧ (∑ i ∈ range 16, powVal (256+i))=19776515764 := by decide +kernel

theorem front272 : (∑ i ∈ range 272, countVal i)=55 ∧ (∑ i ∈ range 272, powVal i)=57374752375 := by
  change (∑ i ∈ range (256+16), countVal i)=55 ∧ (∑ i ∈ range (256+16), powVal i)=57374752375
  rw [sum_range_add,sum_range_add,front256.1,front256.2,chunk256.1,chunk256.2]
  decide

theorem chunk272 : (∑ i ∈ range 16, countVal (272+i))=3 ∧ (∑ i ∈ range 16, powVal (272+i))=18536426883 := by decide +kernel

theorem front288 : (∑ i ∈ range 288, countVal i)=58 ∧ (∑ i ∈ range 288, powVal i)=75911179258 := by
  change (∑ i ∈ range (272+16), countVal i)=58 ∧ (∑ i ∈ range (272+16), powVal i)=75911179258
  rw [sum_range_add,sum_range_add,front272.1,front272.2,chunk272.1,chunk272.2]
  decide

theorem chunk288 : (∑ i ∈ range 16, countVal (288+i))=1 ∧ (∑ i ∈ range 16, powVal (288+i))=7370050801 := by decide +kernel

theorem front304 : (∑ i ∈ range 304, countVal i)=59 ∧ (∑ i ∈ range 304, powVal i)=83281230059 := by
  change (∑ i ∈ range (288+16), countVal i)=59 ∧ (∑ i ∈ range (288+16), powVal i)=83281230059
  rw [sum_range_add,sum_range_add,front288.1,front288.2,chunk288.1,chunk288.2]
  decide

theorem chunk304 : (∑ i ∈ range 16, countVal (304+i))=4 ∧ (∑ i ∈ range 16, powVal (304+i))=37933789924 := by decide +kernel

theorem front320 : (∑ i ∈ range 320, countVal i)=63 ∧ (∑ i ∈ range 320, powVal i)=121215019983 := by
  change (∑ i ∈ range (304+16), countVal i)=63 ∧ (∑ i ∈ range (304+16), powVal i)=121215019983
  rw [sum_range_add,sum_range_add,front304.1,front304.2,chunk304.1,chunk304.2]
  decide

theorem chunk320 : (∑ i ∈ range 16, countVal (320+i))=1 ∧ (∑ i ∈ range 16, powVal (320+i))=12003612721 := by decide +kernel

theorem front336 : (∑ i ∈ range 336, countVal i)=64 ∧ (∑ i ∈ range 336, powVal i)=133218632704 := by
  change (∑ i ∈ range (320+16), countVal i)=64 ∧ (∑ i ∈ range (320+16), powVal i)=133218632704
  rw [sum_range_add,sum_range_add,front320.1,front320.2,chunk320.1,chunk320.2]
  decide

theorem chunk336 : (∑ i ∈ range 16, countVal (336+i))=3 ∧ (∑ i ∈ range 16, powVal (336+i))=42231728643 := by decide +kernel

theorem front352 : (∑ i ∈ range 352, countVal i)=67 ∧ (∑ i ∈ range 352, powVal i)=175450361347 := by
  change (∑ i ∈ range (336+16), countVal i)=67 ∧ (∑ i ∈ range (336+16), powVal i)=175450361347
  rw [sum_range_add,sum_range_add,front336.1,front336.2,chunk336.1,chunk336.2]
  decide

theorem chunk352 : (∑ i ∈ range 16, countVal (352+i))=3 ∧ (∑ i ∈ range 16, powVal (352+i))=50278841763 := by decide +kernel

theorem front368 : (∑ i ∈ range 368, countVal i)=70 ∧ (∑ i ∈ range 368, powVal i)=225729203110 := by
  change (∑ i ∈ range (352+16), countVal i)=70 ∧ (∑ i ∈ range (352+16), powVal i)=225729203110
  rw [sum_range_add,sum_range_add,front352.1,front352.2,chunk352.1,chunk352.2]
  decide

theorem chunk368 : (∑ i ∈ range 16, countVal (368+i))=3 ∧ (∑ i ∈ range 16, powVal (368+i))=61507278243 := by decide +kernel


end FourthRep
end

section
namespace FourthRep
open Finset
theorem front384 : (∑ i ∈ range 384, countVal i)=73 ∧ (∑ i ∈ range 384, powVal i)=287236481353 := by
  change (∑ i ∈ range (368+16), countVal i)=73 ∧ (∑ i ∈ range (368+16), powVal i)=287236481353
  rw [sum_range_add,sum_range_add,front368.1,front368.2,chunk368.1,chunk368.2]
  decide

theorem chunk384 : (∑ i ∈ range 16, countVal (384+i))=2 ∧ (∑ i ∈ range 16, powVal (384+i))=47738641922 := by decide +kernel

theorem front400 : (∑ i ∈ range 400, countVal i)=75 ∧ (∑ i ∈ range 400, powVal i)=334975123275 := by
  change (∑ i ∈ range (384+16), countVal i)=75 ∧ (∑ i ∈ range (384+16), powVal i)=334975123275
  rw [sum_range_add,sum_range_add,front384.1,front384.2,chunk384.1,chunk384.2]
  decide

theorem chunk400 : (∑ i ∈ range 2, countVal (400+i))=1 ∧ (∑ i ∈ range 2, powVal (400+i))=25856961601 := by decide +kernel

theorem front402 : (∑ i ∈ range 402, countVal i)=76 ∧ (∑ i ∈ range 402, powVal i)=360832084876 := by
  change (∑ i ∈ range (400+2), countVal i)=76 ∧ (∑ i ∈ range (400+2), powVal i)=360832084876
  rw [sum_range_add,sum_range_add,front400.1,front400.2,chunk400.1,chunk400.2]
  decide


end FourthRep
end

section
namespace FourthRep
open Finset
theorem large_weight {p : ℕ} (hp : p.Prime) (big : 7 ≤ p) : p^4=240*weight p+1 := by
  have div (d : ℕ) (n1 : 1<d) (n2 : d<7) : p%d ≠ 0 := by
    intro h
    have h' := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h)
    omega
  have h2 := div 2 (by decide) (by decide)
  have h3 := div 3 (by decide) (by decide)
  have h5 := div 5 (by decide) (by decide)
  have tbl : ∀ u ∈ range 240, u%2≠0 → u%3≠0 → u%5≠0 → u^4%240=1 := by decide +kernel
  have t := tbl (p%240) (mem_range.mpr (Nat.mod_lt _ (by decide))) (by omega) (by omega) (by omega)
  rw [← Nat.pow_mod] at t
  unfold weight
  omega


end FourthRep
end

section
namespace FourthRep
open Finset
theorem count_as_sum (n : ℕ) : (primes n).card = ∑ p ∈ range n, countVal p := by
  simp [countVal,primes]

theorem powers_as_sum (n : ℕ) : (∑ p ∈ primes n, p^4) = ∑ p ∈ range n, powVal p := by
  simp [powVal,primes,sum_filter]

theorem prime_weight_at (n p : ℕ) (h : p ∈ primes n) : p^4=240*weight p+1 := by
  have hp : 7 ≤ p ∧ p.Prime := (mem_filter.mp h).2
  exact large_weight hp.2 hp.1

theorem facts : (primes 402).card=76 ∧ (∑ p ∈ primes 402,p^4)=360832084876 ∧
    (∀ p ∈ primes 764, p^4=240*weight p+1) ∧
    (({2,3,5} : Finset ℕ).powerset.image (fun s => ∑ p ∈ s,p^4))=offsets := by
  exact ⟨(count_as_sum 402).trans front402.1,(powers_as_sum 402).trans front402.2,
    prime_weight_at 764,by decide +kernel⟩

end FourthRep
end

section
namespace FourthRep
open Finset
theorem bounded_card {s : Finset ℕ} (hp : s ⊆ primes 764) (bound : (∑ p ∈ s,p^4) ≤ B) :
    s.card ≤ 75 := by
  have bval : B=340250525752 := rfl
  by_contra bad
  have card : (primes 402).card ≤ s.card := by rw [facts.1]; omega
  have small : ∀ p ∈ primes 402, p^4 ≤ 401^4 := by
    intro p h
    have lt := mem_range.mp (mem_filter.mp h).1
    exact Nat.pow_le_pow_left (by omega) 4
  have big : ∀ p ∈ s\primes 402, 401^4 ≤ p^4 := by
    intro p h
    have hm := mem_sdiff.mp h
    have hbig := (mem_filter.mp (hp hm.1)).2
    have lim : ¬ p < 402 := fun lt => hm.2 (mem_filter.mpr ⟨mem_range.mpr lt,hbig⟩)
    exact Nat.pow_le_pow_left (by omega) 4
  have low := minimum_sum (primes 402) s (fun p => p^4) (401^4) small big card
  rw [facts.2.1] at low
  omega


end FourthRep
end

section
namespace FourthRep
open Finset
theorem sum_weights {s : Finset ℕ} (hp : s ⊆ primes 764) :
    (∑ p ∈ s,p^4) = 240*(∑ p ∈ s,weight p)+s.card := by
  calc
    _ = ∑ p ∈ s, (240*weight p+1) := sum_congr rfl (fun p h => facts.2.2.1 p (hp h))
    _ = _ := by rw [sum_add_distrib,← mul_sum]; simp


end FourthRep
end

section
namespace FourthRep
open Finset
theorem rep_iff {m : ℕ} (leB : m ≤ B) : BRep m ↔
    ∃ e ∈ offsets, ∃ k ≤ 75, ∃ q ≤ B/240, 240*q+k+e=m ∧ Reach k q := by
  have bval : B=340250525752 := rfl
  constructor
  · rintro ⟨s,hprime,htotal⟩
    let t := s.filter (fun p => 7 ≤ p)
    have ts : t ⊆ s := filter_subset _ _
    have valid : t ⊆ primes 764 := by
      intro p hp
      have h := mem_filter.mp hp
      have powBound : p^4 ≤ ∑ j ∈ s,j^4 := single_le_sum (f:=fun j : ℕ => j^4) (fun j _ => Nat.zero_le _) h.1
      have pBound : p < 764 := by
        by_contra bad
        have high := Nat.pow_le_pow_left (show 764 ≤ p by omega) 4
        omega
      exact mem_filter.mpr ⟨mem_range.mpr pBound,h.2,hprime p h.1⟩
    have minor : s\t ⊆ ({2,3,5}:Finset ℕ) := by
      intro p hp
      have h := mem_sdiff.mp hp
      have hpr := hprime p h.1
      have low : p < 7 := by
        by_contra notLow
        exact h.2 (mem_filter.mpr ⟨h.1,by omega⟩)
      have check : ∀ p ∈ range 7, p.Prime → p ∈ ({2,3,5}:Finset ℕ) := by decide
      exact check p (mem_range.mpr low) hpr
    let e := ∑ p ∈s\t,p^4
    have he : e ∈ offsets := by
      rw [← facts.2.2.2]
      exact mem_image.mpr ⟨s\t,mem_powerset.mpr minor,rfl⟩
    have sep := sum_sdiff (f:=fun p : ℕ => p^4) ts
    have low : (∑ p ∈t,p^4) ≤B := by omega
    have w := sum_weights valid
    refine ⟨e,he,t.card,bounded_card valid low,∑ p ∈ t,weight p,?_,?_,t,valid,rfl,rfl⟩
    · omega
    · dsimp [e]; omega
  · rintro ⟨e,he,k,hk,q,hq,hm,t,sub,n,sw⟩
    rw [← facts.2.2.2] at he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp he
    have minor := mem_powerset.mp hs
    have dis : Disjoint t s := by
      rw [Finset.disjoint_left]
      intro p ht hs
      have high := (mem_filter.mp (sub ht)).2.1
      have low := minor hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at low
      omega
    have issmall : ∀ p ∈ ({2,3,5}:Finset ℕ), p.Prime := by decide
    refine ⟨t∪s, ?_, ?_⟩
    · intro p hp
      rcases mem_union.mp hp with h | h
      · exact (mem_filter.mp (sub h)).2.2
      · exact issmall p (minor h)
    · rw [sum_union dis, sum_weights sub,sw,n]; exact hm.symm


end FourthRep
end

section
namespace FourthAssembly
open Finset
open Finset
open FourthRep (B)

def bigList : List ℕ := (List.range 764).filter (fun p => decide (7 ≤ p ∧ p.Prime))

def runList : List ℕ → List ℕ
  | [] => [1]
  | p::ps => FourthQuotientCount.advance 75 (B/240) (FourthRep.weight p) (runList ps)

theorem run_exact {ps : List ℕ} (distinct : ps.Nodup) :
    FourthQuotientCount.ExactRows FourthRep.weight ps.toFinset 75 (B/240) (runList ps) := by
  induction ps with
  | nil => simpa [runList] using FourthQuotientCount.start_exact FourthRep.weight 75 (B/240)
  | cons p ps ih =>
    rw [List.toFinset_cons,runList]
    apply FourthQuotientCount.advance_exact (ih (List.nodup_cons.mp distinct).2)
    simpa using (List.nodup_cons.mp distinct).1

def table := runList bigList.reverse

theorem cell {k q : ℕ} (hk : k ≤75) (hq : q≤B/240) :
    (FourthQuotientCount.lookup table k).testBit q = true ↔ FourthRep.Reach k q := by
  have distinct : bigList.reverse.Nodup := List.nodup_reverse.mpr ((List.nodup_range).filter _)
  have same : bigList.reverse.toFinset = FourthRep.primes 764 := by
    ext p
    simp [FourthRep.primes,bigList]
  have eq := run_exact distinct k q hk hq
  rw [same] at eq
  exact eq

def choices : List (ℕ × ℕ) := (List.range 76).flatMap fun k =>
  [0,16,81,97,625,641,706,722].map (fun e => (k,e))

theorem in_choices (k e : ℕ) : (k,e) ∈ choices ↔ k≤75 ∧ e∈FourthRep.offsets := by
  simp [choices,FourthRep.offsets,Nat.lt_succ_iff]
  constructor
  · rintro ⟨a,ha,ev⟩
    rcases ev with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all
  · rintro ⟨hk,ev⟩
    exact ⟨k,hk,by simpa using ev⟩

def merge (rows : ℕ → ℕ) (r : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k,e)::ps => if (k+e)%240=r then ((rows k) <<< ((k+e)/240)) ||| merge rows r ps else merge rows r ps

theorem merge_iff (rows : ℕ → ℕ) (r q : ℕ) (ps : List (ℕ × ℕ)) :
    (merge rows r ps).testBit q = true ↔ ∃ k e, (k,e)∈ps ∧ (k+e)%240=r ∧
      (k+e)/240≤q ∧ (rows k).testBit (q-(k+e)/240)=true := by
  induction ps with
  | nil => simp [merge]
  | cons z ps ih =>
    obtain ⟨k,e⟩ := z
    simp only [merge, List.mem_cons, Prod.mk.injEq]
    by_cases eq : (k+e)%240=r
    · rw [if_pos eq, Nat.testBit_lor, Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
        decide_eq_true_eq,ih]
      constructor
      · rintro (⟨a,b⟩|⟨i,j,h,ha,hb,hc⟩)
        · exact ⟨k,e,Or.inl ⟨rfl,rfl⟩,eq,a,b⟩
        · exact ⟨i,j,Or.inr h,ha,hb,hc⟩
      · rintro ⟨i,j,(⟨rfl,rfl⟩|hm),ha,hb,hc⟩
        · exact Or.inl ⟨hb,hc⟩
        · exact Or.inr ⟨i,j,hm,ha,hb,hc⟩
    · rw [if_neg eq,ih]
      constructor
      · rintro ⟨i,j,h,ha,hb,hc⟩; exact ⟨i,j,Or.inr h,ha,hb,hc⟩
      · rintro ⟨i,j,(⟨rfl,rfl⟩|hm),ha,hb,hc⟩
        · exact (eq ha).elim
        · exact ⟨i,j,hm,ha,hb,hc⟩

def residueRow (r : ℕ) := merge (FourthQuotientCount.lookup table) r choices

theorem rep_bit (r q : ℕ) (hr:r<240) (limit:240*q+r≤B) :
    (residueRow r).testBit q = true ↔ FourthRep.BRep (240*q+r) := by
  rw [residueRow, merge_iff,FourthRep.rep_iff limit]
  constructor
  · rintro ⟨k,e,chosen,rem,lo,bit⟩
    obtain ⟨hk,he⟩ := (in_choices k e).mp chosen
    have bounds : q-(k+e)/240≤B/240 := by omega
    exact ⟨e,he,k,hk,q-(k+e)/240,bounds,by omega,(cell hk bounds).mp bit⟩
  · rintro ⟨e,he,k,hk,t,ht,eq,reach⟩
    have rem : (k+e)%240=r := by omega
    have tEq : q-(k+e)/240=t := by omega
    exact ⟨k,e,(in_choices k e).mpr ⟨hk,he⟩,rem,by omega,tEq ▸ (cell hk ht).mpr reach⟩

def missing (v len : ℕ) : ℕ := (v % (1 <<< len)) ^^^ ((1 <<< len)-1)

theorem bit_missing (v len i : ℕ) : (missing v len).testBit i =
    (decide (i<len) && !(v.testBit i)) := by
  simp only [missing,Nat.one_shiftLeft,Nat.testBit_xor,Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one]
  by_cases h : i<len <;> cases v.testBit i <;> simp [h]

theorem missing_count (v l n : ℕ) (enough : l ≤ 32*n) (small:n<4294967295) :
    FourthPop.fastCount n (missing v l) = ((range l).filter (fun i => v.testBit i=false)).card := by
  rw [FourthPop.fastCount_spec n _ small]
  calc
    _ = ∑ i ∈ range l, (if (missing v l).testBit i then 1 else 0 : ℕ) := by
      symm
      apply Finset.sum_subset (range_mono enough)
      intro i _ notMember
      have hi : ¬i<l := by simpa using notMember
      simp [bit_missing,hi]
    _ = ∑ i ∈ range l, (if v.testBit i=false then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      cases h : v.testBit i <;> simp [bit_missing,mem_range.mp hi,h]
    _ = _ := by simp

def finiteCount : ℕ :=
  ∑ r ∈ range 240, FourthPop.fastCount ((B/240+32)/32)
    (missing (residueRow r) ((B-r)/240+1))

end FourthAssembly
end

section

end

section
namespace FourthPaged


def slice (v offset : ℕ) := (v >>> offset) % (1 <<< W)

theorem slice_bit (v offset i : ℕ) :
    (slice v offset).testBit i = (decide (i < W) && v.testBit (offset+i)) := by
  simp [slice,Nat.one_shiftLeft,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

def combine (dst lo hi r : ℕ) : ℕ :=
  (dst ||| (lo <<< r) ||| (hi >>> (W-r))) % (1 <<< W)

def step (dst src b w : ℕ) : ℕ :=
  if b < w/W then slice dst (W*b) else
  let prev := if w/W < b then slice src (W*(b-w/W-1)) else 0
  combine (slice dst (W*b)) (slice src (W*(b-w/W))) prev (w%W)

set_option maxHeartbeats 400000 in
theorem step_exact (dst src b w : ℕ) :
    step dst src b w = slice (dst ||| (src <<< w)) (W*b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have rem : w%W < W := Nat.mod_lt _ (by decide)
  have decomp := Nat.div_add_mod w W
  by_cases high : W  ≤  i
  · have no : ¬ i < W := by simp only [W] at *; omega
    unfold step combine
    split <;> simp [slice_bit, Nat.one_shiftLeft,Nat.testBit_mod_two_pow,no]
  have small : i < W := by simp only [W] at *; omega
  rw [slice_bit]
  simp only [decide_eq_true small,Bool.true_and,Nat.testBit_lor,Nat.testBit_shiftLeft]
  unfold step
  by_cases left : b < w/W
  · have under : ¬w  ≤  W*b+i := by simp only [W] at *; omega
    rw [if_pos left,slice_bit]
    simp [small,under]
  rw [if_neg left]
  unfold combine
  simp only [Nat.one_shiftLeft,Nat.testBit_mod_two_pow,decide_eq_true small,Bool.true_and,
    Nat.testBit_lor,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,slice_bit]
  by_cases inside : w%W  ≤  i
  · have valid : w  ≤  W*b+i := by simp only [W] at *; omega
    have target : W*(b-w/W)+(i-w%W)=W*b+i-w := by simp only [W] at *; omega
    have lower : i-w%W < W := by simp only [W] at *; omega
    have upper : ¬ W-w%W+i < W := by simp only [W] at *; omega
    split <;> simp [slice_bit,valid,inside,target,lower,upper]
  · have below : ¬ w%W ≤ i := inside
    by_cases has : w/W < b
    · have valid : w  ≤  W*b+i := by simp only [W] at *; omega
      have reach : W*(b-w/W-1)+(W-w%W+i)=W*b+i-w := by simp only [W] at *; omega
      have upper : W-w%W+i < W := by simp only [W] at *; omega
      rw [if_pos has]
      simp [slice_bit,valid,below,reach,upper]
    · have under : ¬ w  ≤  W*b+i := by simp only [W] at *; omega
      rw [if_neg has]
      simp [under,below]

end FourthPaged
namespace FourthPaged





theorem value_store (v : ℕ) : value (store v) = v := by
  unfold store
  split
  · subst v; rfl
  split
  · next h => exact h.2.symm
  · rfl


theorem clip_eq (v : ℕ) : clip v = v%modulus := by
  unfold clip
  split
  · next h =>
      by_cases zero : v=0
      · simp [zero]
      exact (Nat.mod_eq_of_lt (by simpa [modulus,shiftRuntime_eq,Nat.one_shiftLeft] using (Nat.log2_lt zero).mp h)).symm
  · rfl


theorem full_left (a b r : ℕ) : combine fullWord a b r = fullWord := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [combine,fullWord,modulus,shiftRuntime_eq,Nat.one_shiftLeft,Nat.testBit_mod_two_pow,
    Nat.testBit_two_pow_sub_one,Nat.testBit_lor]
  by_cases small : i < W <;> simp [small]

theorem zero_sources (v r : ℕ) (bound : v < modulus) : combine v 0 0 r=v := by
  simp [combine,modulus] at *
  exact Nat.mod_eq_of_lt bound

theorem full_sources (v r : ℕ) (hr : r ≤ W) : combine v fullWord fullWord r = fullWord := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [combine,fullWord,modulus,shiftRuntime_eq,Nat.one_shiftLeft,Nat.testBit_mod_two_pow,
    Nat.testBit_two_pow_sub_one,Nat.testBit_lor,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases small : i < W
  · by_cases low : r ≤ i
    · have inrange : i-r < W := by omega
      simp [small,low,inrange]
    · have inrange : W-r+i < W := by omega
      simp [small,low,inrange]
  · simp [small]

theorem mix_exact (dst lo hi : Chunk) (r : ℕ) (bounded : value dst < modulus) (hr : r ≤ W) :
    value (mix dst lo hi r) = combine (value dst) (value lo) (value hi) r := by
  cases dst <;> cases lo <;> cases hi <;>
    first | exact (full_left _ _ _).symm | exact (zero_sources _ _ bounded).symm |
      exact (full_sources _ _ hr).symm | exact (value_store _).trans (clip_eq _)

end FourthPaged
namespace FourthPaged





theorem scan_len (r : ℕ) (prev : Chunk) (xs ys : Row) : (scan r prev xs ys).length=xs.length := by
  induction xs generalizing prev ys with
  | nil => rfl
  | cons x xs ih => simp [scan,ih]

theorem align_len (d r : ℕ) (xs ys : Row) : (align d r xs ys).length=xs.length := by
  induction d generalizing xs with
  | zero => exact scan_len _ _ _ _
  | succ d ih => cases xs <;> simp [align,ih]

theorem scan_item (r : ℕ) (prev : Chunk) (xs ys : Row) (i : ℕ) (valid : i < xs.length) :
    item (scan r prev xs ys) i =
    mix (item xs i) (item ys i) (if i=0 then prev else item ys (i-1)) r := by
  induction xs generalizing prev ys i with
  | nil => simp at valid
  | cons x xs ih =>
    cases i with
    | zero => cases ys <;> rfl
    | succ i =>
      have h : i < xs.length := by simpa using valid
      change item (scan r (ys.head?.getD .zero) xs ys.tail) i = _
      rw [ih _ _ _ h]
      cases ys <;> cases i <;> rfl

theorem align_item (d r : ℕ) (xs ys : Row) (i : ℕ) (valid : i < xs.length) :
    item (align d r xs ys) i = if i < d then item xs i else
      mix (item xs i) (item ys (i-d)) (if d < i then item ys (i-d-1) else .zero) r := by
  induction d generalizing xs i with
  | zero =>
    rw [align,scan_item _ _ _ _ _ valid]
    cases i <;> rfl
  | succ d ih =>
    cases xs with
    | nil => simp at valid
    | cons x xs =>
      cases i with
      | zero => rfl
      | succ i =>
        have h : i < xs.length := by simpa using valid
        change item (align d r xs ys) i = _
        rw [ih _ _ h]
        by_cases id : i < d
        · have id' : i+1 < d+1 := by omega
          simp only [if_pos id,if_pos id']; rfl
        · simp only [if_neg id,Nat.add_sub_add_right,Nat.succ_lt_succ_iff]
          rfl

def reflects (xs : Row) (v : ℕ) : Prop := ∀ b, b < xs.length → value (item xs b) = slice v (W*b)

theorem align_exact (dst src : Row) (d s w : ℕ) (len : dst.length = src.length)
    (oldD : reflects dst d) (oldS : reflects src s) :
    reflects (align (w/W) (w%W) dst src) (d ||| (s <<< w)) := by
  intro b valid
  rw [align_len] at valid
  rw [← step_exact,align_item _ _ _ _ _ valid]
  unfold step
  by_cases before : b < w/W
  · simp [before,oldD _ valid]
  · simp only [if_neg before]
    have s1 : b-w/W < src.length := lt_of_le_of_lt (Nat.sub_le b _) (len ▸ valid)
    have bound : value (item dst b) < modulus := by
      rw [oldD _ valid]; exact Nat.mod_lt _ (by rw [Nat.one_shiftLeft]; exact Nat.two_pow_pos _)
    rw [mix_exact _ _ _ _ bound (Nat.le_of_lt (Nat.mod_lt _ (by decide))),oldD _ valid,oldS _ s1]
    by_cases neighbor : w/W < b
    · have s2 : b-w/W-1 < src.length := lt_of_le_of_lt (Nat.sub_le _ _) s1
      simp [neighbor,oldS _ s2]
    · simp [neighbor,value]

end FourthPaged


namespace FourthPaged








def denseCell (w : ℕ) (old : List ℕ) : ℕ → ℕ
  | 0 => FourthQuotientCount.lookup old 0
  | k+1 => FourthQuotientCount.lookup old (k+1) ||| (FourthQuotientCount.lookup old k <<< w)

def denseUp (C w : ℕ) (old : List ℕ) := (List.range (C+1)).map (denseCell w old)

def dense (C : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | w::ws => denseUp C w (dense C ws)

def agrees (n : ℕ) (pg : PGTable) (raw : List ℕ) : Prop :=
  ∀ k, (fetch n pg k).length=n  ∧  reflects (fetch n pg k) (FourthQuotientCount.lookup raw k)

theorem blank_ok (n : ℕ) : reflects (blank n) 0 := by
  intro i valid
  have h : i < n := by simpa [blank] using valid
  simp [blank,item,h,slice,value]

theorem start_ok (n : ℕ) : agrees n [start n] [1] := by
  intro k
  cases k with
  | zero =>
    constructor
    · simp [fetch,start]
    · change reflects (start n) 1
      intro b h
      have ls : b < n := by simpa [start] using h
      have idx : item (start n) b = if b=0 then .data 1 else .zero := by simp [item,start,List.getElem?_range ls]
      rw [idx]
      by_cases zero : b=0
      · subst b
        simp [value,slice,Nat.mod_eq_of_lt (show 1 < 1 <<< W by rw [Nat.one_shiftLeft];exact Nat.one_lt_two_pow (by decide))]
      · have wp : 0 < W*b := Nat.mul_pos (by decide) (by omega)
        have qt : 1 < 2^(W*b) := Nat.one_lt_two_pow (Nat.ne_of_gt wp)
        simp [zero,value,slice,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt qt]
  | succ k =>
    change (blank n).length=n  ∧  reflects (blank n) 0
    exact ⟨by simp [blank],blank_ok n⟩

theorem up_ok {n C w : ℕ} {pg : PGTable} {raw : List ℕ} (old : agrees n pg raw) :
    agrees n (up n C w pg) (denseUp C w raw) := by
  intro k
  by_cases index : k < C+1
  · have pgVal : fetch n (up n C w pg) k = upCell n w pg k := by
      simp [fetch,up,List.getElem?_range index]
    have dVal : FourthQuotientCount.lookup (denseUp C w raw) k = denseCell w raw k := by
      simp [FourthQuotientCount.lookup,denseUp,List.getElem?_range index]
    rw [pgVal,dVal]
    cases k with
    | zero => exact old 0
    | succ k =>
      obtain ⟨loN,lo⟩ := old k
      obtain ⟨hiN,hi⟩ := old (k+1)
      exact ⟨(align_len _ _ _ _).trans hiN,align_exact _ _ _ _ _ (hiN.trans loN.symm) hi lo⟩
  · have pgO : (up n C w pg).length  ≤  k := by simpa [up] using Nat.le_of_not_gt index
    have dO : (denseUp C w raw).length  ≤  k := by simpa [denseUp] using Nat.le_of_not_gt index
    simp only [fetch,List.getElem?_eq_none pgO,Option.getD_none,FourthQuotientCount.lookup,List.getElem?_eq_none dO]
    exact ⟨by simp [blank],blank_ok n⟩

theorem levels_ok (n C : ℕ) (ws : List ℕ) : agrees n (levels n C ws) (dense C ws) := by
  induction ws with
  | nil => exact start_ok n
  | cons w ws ih => exact up_ok ih

def limited (C H : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | w::ws => FourthQuotientCount.advance C H w (limited C H ws)

theorem dense_limited (C H : ℕ) (ws : List ℕ) (k q : ℕ) (hk:k ≤ C) (hq:q ≤ H) :
    (FourthQuotientCount.lookup (dense C ws) k).testBit q =
    (FourthQuotientCount.lookup (limited C H ws) k).testBit q := by
  induction ws generalizing k q with
  | nil => rfl
  | cons w ws ih =>
    have index : k < C+1 := by omega
    have pgVal : FourthQuotientCount.lookup (dense C (w::ws)) k = denseCell w (dense C ws) k := by
      simp [dense,denseUp,FourthQuotientCount.lookup,List.getElem?_range index]
    have dVal : FourthQuotientCount.lookup (limited C H (w::ws)) k = FourthQuotientCount.newCell H w (limited C H ws) k := by
      simp [limited,FourthQuotientCount.advance,FourthQuotientCount.lookup,List.getElem?_range index]
    rw [pgVal,dVal]
    cases k with
    | zero => exact ih 0 q (by omega) hq
    | succ k =>
      change (FourthQuotientCount.lookup (dense C ws) (k+1) ||| (FourthQuotientCount.lookup (dense C ws) k <<< w)).testBit q = _
      have same := ih (k+1) q hk hq
      by_cases good : w ≤ H
      · simp only [FourthQuotientCount.newCell,if_pos good,Nat.testBit_lor,Nat.testBit_shiftLeft,same]
        by_cases le : w ≤ q
        · have below : q-w  ≤  H-w := by omega
          rw [FourthQuotientCount.trim_bit _ _ _ below,ih k (q-w) (by omega) (by omega)]
        · simp [le]
      · have below : ¬ w ≤ q := by omega
        simp [FourthQuotientCount.newCell,good,Nat.testBit_shiftLeft,below,same]

end FourthPaged


namespace FourthPaged
open Finset
open FourthRep (B)


theorem merged_ok {n : ℕ} {pg : PGTable} {raw : List ℕ} (valid : agrees n pg raw)
    (r : ℕ) (ps : List (ℕ×ℕ)) : (merged n pg r ps).length=n  ∧ 
    reflects (merged n pg r ps) (FourthAssembly.merge (FourthQuotientCount.lookup raw) r ps) := by
  induction ps with
  | nil => exact ⟨by simp [merged,blank],blank_ok n⟩
  | cons z xs ih =>
    obtain ⟨k,e⟩ := z
    by_cases h : (k+e)%240=r
    · simp only [merged,h,if_true,FourthAssembly.merge,align_len,ih.1,true_and]
      rw [Nat.lor_comm]
      exact align_exact _ _ _ _ _ (ih.1.trans (valid k).1.symm) ih.2 (valid k).2
    · simpa [merged,FourthAssembly.merge,h] using ih

def chunkMiss (c : Chunk) (l : ℕ) : ℕ :=
  match c with
  | .zero => l
  | .full => 0
  | .data x => FourthPop.fastCount ((l+31)/32) (FourthAssembly.missing x l)

theorem chunkMiss_spec (c : Chunk) (l : ℕ) (bound : l  ≤  W) :
    chunkMiss c l = ∑ i ∈ range l, (if (value c).testBit i then 0 else 1 : ℕ) := by
  cases c with
  | zero => simp [chunkMiss,value]
  | full =>
    change 0=∑ i ∈ range l, (if fullWord.testBit i then 0 else 1 : ℕ)
    symm
    apply sum_eq_zero
    intro i hi
    have small : i < W := lt_of_lt_of_le (mem_range.mp hi) bound
    simp [fullWord,modulus,shiftRuntime_eq,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,small]
  | data x =>
    have ok : (l+31)/32 < 4294967295 := by simp only [W] at bound; omega
    rw [chunkMiss,FourthAssembly.missing_count _ _ _ (by omega) ok]
    calc
      _ = ∑ i ∈ range l, (if x.testBit i=false then 1 else 0 : ℕ) := by simp
      _ = _ := Finset.sum_congr rfl (fun i _ => by cases h : x.testBit i <;> simp [value,h])

def tally : Row → ℕ → ℕ
  | [], _ => 0
  | x::xs, l => if l=0 then 0 else chunkMiss x (min l W) + tally xs (l-W)

@[simp] theorem tally_zero (xs : Row) : tally xs 0 = 0 := by cases xs <;> simp [tally]

def reads (xs : Row) (v start : ℕ) : Prop :=
  ∀ i, i < xs.length → value (item xs i) = slice v (W*(start+i))

theorem tally_spec (xs : Row) (l v first : ℕ) (fits : l  ≤  W*xs.length) (ok : reads xs v first) :
    tally xs l = ∑ i ∈ range l, (if v.testBit (W*first+i) then 0 else 1 : ℕ) := by
  induction xs generalizing l first with
  | nil =>
    have le : l=0 := by simpa using fits
    simp [le,tally]
  | cons x xs ih =>
    by_cases emp : l=0
    · simp [emp]
    have init := ok 0 (by simp)
    change value x = slice v (W*(first+0)) at init
    rw [Nat.add_zero] at init
    have head (n : ℕ) (hn : n  ≤  W) : chunkMiss x n = ∑ i ∈ range n, (if v.testBit (W*first+i) then 0 else 1 : ℕ) := by
      rw [chunkMiss_spec x n hn]
      apply sum_congr rfl
      intro i hi
      have small : i < W := lt_of_lt_of_le (mem_range.mp hi) hn
      simp [init,slice_bit,small]
    by_cases one : l  ≤  W
    · simp [tally,emp,Nat.min_eq_left one,Nat.sub_eq_zero_of_le one,head _ one]
    have large : W  ≤  l := by omega
    rw [tally,if_neg emp,Nat.min_eq_right large,head _ le_rfl]
    have rest : reads xs v (first+1) := by
      intro i hi
      have val := ok (i+1) (by simpa using hi)
      change value (item xs i) = slice v (W*(first+(i+1))) at val
      simpa [Nat.add_assoc,Nat.add_comm 1 i] using val
    have restFits : l-W  ≤  W*xs.length := by
      simp only [List.length_cons,Nat.mul_succ] at fits
      omega
    rw [ih _ _ restFits rest]
    conv_rhs => rw [← Nat.add_sub_of_le large, Finset.sum_range_add]
    apply congrArg (fun rest : ℕ => (∑ i ∈ range W, (if v.testBit (W*first+i) then 0 else 1 : ℕ)) + rest)
    apply sum_congr rfl
    intro i _
    rw [Nat.mul_succ,Nat.add_assoc]

end FourthPaged


namespace FourthPaged
open Finset
open FourthRep (B)


def pagedAnswer (bound C : ℕ) (ws : List ℕ) (options : List (ℕ×ℕ)) : ℕ :=
  let n := pageCount bound
  let pg := levels n C ws
  ∑ r ∈ range 240, tally (merged n pg r options) ((bound-r)/240+1)

def weights := FourthAssembly.bigList.reverse.map FourthRep.weight

def answer := pagedAnswer B 75 weights FourthAssembly.choices

theorem limited_eq (ps : List ℕ) :
    limited 75 (B/240) (ps.map FourthRep.weight) = FourthAssembly.runList ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [limited,FourthAssembly.runList,ih]

theorem rowIff (r q : ℕ) (bound:q  ≤  B/240) :
    (FourthAssembly.merge (FourthQuotientCount.lookup (dense 75 weights)) r FourthAssembly.choices).testBit q=true ↔
      (FourthAssembly.residueRow r).testBit q=true := by
  rw [FourthAssembly.residueRow,FourthAssembly.merge_iff,FourthAssembly.merge_iff]
  have eq (k e : ℕ) (c : (k,e) ∈ FourthAssembly.choices) :
      (FourthQuotientCount.lookup (dense 75 weights) k).testBit (q-(k+e)/240) =
      (FourthQuotientCount.lookup FourthAssembly.table k).testBit (q-(k+e)/240) := by
    have hk := ((FourthAssembly.in_choices _ _).mp c).1
    have same := dense_limited 75 (B/240) weights k (q-(k+e)/240) hk (by omega)
    simpa only [weights,limited_eq,FourthAssembly.table] using same
  constructor
  · rintro ⟨k,e,c,rem,lo,bit⟩
    exact ⟨k,e,c,rem,lo,(eq k e c) ▸ bit⟩
  · rintro ⟨k,e,c,rem,lo,bit⟩
    exact ⟨k,e,c,rem,lo,(eq k e c).symm ▸ bit⟩

set_option maxRecDepth 3000 in
theorem answer_eq : answer = FourthAssembly.finiteCount := by
  unfold answer pagedAnswer FourthAssembly.finiteCount
  apply sum_congr rfl
  intro r hr
  have good := merged_ok (levels_ok (pageCount B) 75 weights) r FourthAssembly.choices
  have limit : B/240+1  ≤  W*pageCount B := by decide
  have fit : (B-r)/240+1  ≤  W*(merged (pageCount B) (levels (pageCount B) 75 weights) r FourthAssembly.choices).length := by
    rw [good.1]
    omega
  have read : reads (merged (pageCount B) (levels (pageCount B) 75 weights) r FourthAssembly.choices)
      (FourthAssembly.merge (FourthQuotientCount.lookup (dense 75 weights)) r FourthAssembly.choices) 0 := by
    intro i hi
    simpa using good.2 i hi
  have sum := tally_spec _ _ _ 0 fit read
  simp only [Nat.mul_zero,Nat.zero_add] at sum
  rw [sum,FourthAssembly.missing_count _ _ _ (by omega) (by decide)]
  calc
    _ = ∑ i ∈ range ((B-r)/240+1), (if (FourthAssembly.residueRow r).testBit i=false then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro i hi
      have bound := mem_range.mp hi
      have eq := rowIff r i (by omega)
      cases a : (FourthAssembly.merge (FourthQuotientCount.lookup (dense 75 weights)) r FourthAssembly.choices).testBit i <;>
        cases b : (FourthAssembly.residueRow r).testBit i <;> simp_all only [Bool.false_eq_true,not_true_eq_false,if_true,if_false,iff_false,iff_true,Bool.true_eq_false]
    _ = _ := by simp

end FourthPaged

namespace FourthNative

theorem sumN_eq (n : ℕ) (f : ℕ → ℕ) : sumN n f = ∑ i ∈ Finset.range n, f i := by
  unfold sumN
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem bits_eq (n x : ℕ) : countBits n x=FourthPop.fastCount n x := by
  simp [countBits,FourthPop.fastCount,FourthPop.fastMask,sumN_eq]

theorem count_eq (c : FourthPaged.Chunk) (l : ℕ) : countChunk c l=FourthPaged.chunkMiss c l := by
  cases c <;> simp [countChunk,FourthPaged.chunkMiss,bits_eq,missing,FourthAssembly.missing]

theorem tally_eq (xs : FourthPaged.Row) (l : ℕ) : tally xs l=FourthPaged.tally xs l := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih => simp [tally,FourthPaged.tally,count_eq,ih]

theorem evaluate_eq (b c : ℕ) (ws : List ℕ) (opts : List (ℕ×ℕ)) :
    evaluate b c ws opts=FourthPaged.pagedAnswer b c ws opts := by
  simp [evaluate,FourthPaged.pagedAnswer,sumN_eq,tally_eq]

private theorem segment0 : (((List.range 32).map (0+·)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31] := by decide +kernel

private theorem primePrefix32 : ((List.range 32).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31] := by simpa using segment0

private theorem segment32 : (((List.range 32).map (32+·)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[37,41,43,47,53,59,61] := by decide +kernel

private theorem primePrefix64 : ((List.range 64).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61] := by
  change ((List.range (32+32)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
  rw [List.range_add,List.filter_append,primePrefix32,segment32] <;> rfl

private theorem segment64 : (((List.range 32).map (64+·)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[67,71,73,79,83,89] := by decide +kernel

private theorem primePrefix96 : ((List.range 96).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89] := by
  change ((List.range (64+32)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]
  rw [List.range_add,List.filter_append,primePrefix64,segment64] <;> rfl

private theorem segment96 : (((List.range 32).map (96+·)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[97,101,103,107,109,113,127] := by decide +kernel

private theorem primePrefix128 : ((List.range 128).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127] := by
  change ((List.range (96+32)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]
  rw [List.range_add,List.filter_append,primePrefix96,segment96] <;> rfl

private theorem segment128 : (((List.range 32).map (128+·)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[131,137,139,149,151,157] := by decide +kernel

private theorem primePrefix160 : ((List.range 160).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157] := by
  change ((List.range (128+32)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157]
  rw [List.range_add,List.filter_append,primePrefix128,segment128] <;> rfl

private theorem segment160 : (((List.range 32).map (160+·)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[163,167,173,179,181,191] := by decide +kernel

private theorem primePrefix192 : ((List.range 192).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191] := by
  change ((List.range (160+32)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191]
  rw [List.range_add,List.filter_append,primePrefix160,segment160] <;> rfl

private theorem segment192 : (((List.range 32).map (192+·)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[193,197,199,211,223] := by decide +kernel

private theorem primePrefix224 : ((List.range 224).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223] := by
  change ((List.range (192+32)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223]
  rw [List.range_add,List.filter_append,primePrefix192,segment192] <;> rfl

private theorem segment224 : (((List.range 32).map (224+·)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[227,229,233,239,241,251] := by decide +kernel

private theorem primePrefix256 : ((List.range 256).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] := by
  change ((List.range (224+32)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251]
  rw [List.range_add,List.filter_append,primePrefix224,segment224] <;> rfl

private theorem segment256 : (((List.range 32).map (256+·)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[257,263,269,271,277,281,283] := by decide +kernel

private theorem primePrefix288 : ((List.range 288).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283] := by
  change ((List.range (256+32)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283]
  rw [List.range_add,List.filter_append,primePrefix256,segment256] <;> rfl

private theorem segment288 : (((List.range 32).map (288+·)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[293,307,311,313,317] := by decide +kernel

private theorem primePrefix320 : ((List.range 320).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317] := by
  change ((List.range (288+32)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317]
  rw [List.range_add,List.filter_append,primePrefix288,segment288] <;> rfl

private theorem segment320 : (((List.range 32).map (320+·)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[331,337,347,349] := by decide +kernel

private theorem primePrefix352 : ((List.range 352).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349] := by
  change ((List.range (320+32)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349]
  rw [List.range_add,List.filter_append,primePrefix320,segment320] <;> rfl

private theorem segment352 : (((List.range 32).map (352+·)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[353,359,367,373,379,383] := by decide +kernel

private theorem primePrefix384 : ((List.range 384).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383] := by
  change ((List.range (352+32)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383]
  rw [List.range_add,List.filter_append,primePrefix352,segment352] <;> rfl

private theorem segment384 : (((List.range 32).map (384+·)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[389,397,401,409] := by decide +kernel

private theorem primePrefix416 : ((List.range 416).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409] := by
  change ((List.range (384+32)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409]
  rw [List.range_add,List.filter_append,primePrefix384,segment384] <;> rfl

private theorem segment416 : (((List.range 32).map (416+·)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[419,421,431,433,439,443] := by decide +kernel

private theorem primePrefix448 : ((List.range 448).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443] := by
  change ((List.range (416+32)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443]
  rw [List.range_add,List.filter_append,primePrefix416,segment416] <;> rfl

private theorem segment448 : (((List.range 32).map (448+·)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[449,457,461,463,467,479] := by decide +kernel

private theorem primePrefix480 : ((List.range 480).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479] := by
  change ((List.range (448+32)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479]
  rw [List.range_add,List.filter_append,primePrefix448,segment448] <;> rfl

private theorem segment480 : (((List.range 32).map (480+·)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[487,491,499,503,509] := by decide +kernel

private theorem primePrefix512 : ((List.range 512).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509] := by
  change ((List.range (480+32)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509]
  rw [List.range_add,List.filter_append,primePrefix480,segment480] <;> rfl

private theorem segment512 : (((List.range 32).map (512+·)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[521,523,541] := by decide +kernel

private theorem primePrefix544 : ((List.range 544).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541] := by
  change ((List.range (512+32)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541]
  rw [List.range_add,List.filter_append,primePrefix512,segment512] <;> rfl

private theorem segment544 : (((List.range 32).map (544+·)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[547,557,563,569,571] := by decide +kernel

private theorem primePrefix576 : ((List.range 576).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571] := by
  change ((List.range (544+32)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571]
  rw [List.range_add,List.filter_append,primePrefix544,segment544] <;> rfl

private theorem segment576 : (((List.range 32).map (576+·)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[577,587,593,599,601,607] := by decide +kernel

private theorem primePrefix608 : ((List.range 608).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607] := by
  change ((List.range (576+32)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607]
  rw [List.range_add,List.filter_append,primePrefix576,segment576] <;> rfl

private theorem segment608 : (((List.range 32).map (608+·)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[613,617,619,631] := by decide +kernel

private theorem primePrefix640 : ((List.range 640).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631] := by
  change ((List.range (608+32)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631]
  rw [List.range_add,List.filter_append,primePrefix608,segment608] <;> rfl

private theorem segment640 : (((List.range 32).map (640+·)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[641,643,647,653,659,661] := by decide +kernel

private theorem primePrefix672 : ((List.range 672).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661] := by
  change ((List.range (640+32)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661]
  rw [List.range_add,List.filter_append,primePrefix640,segment640] <;> rfl

private theorem segment672 : (((List.range 32).map (672+·)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[673,677,683,691,701] := by decide +kernel

private theorem primePrefix704 : ((List.range 704).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701] := by
  change ((List.range (672+32)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701]
  rw [List.range_add,List.filter_append,primePrefix672,segment672] <;> rfl

private theorem segment704 : (((List.range 32).map (704+·)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[709,719,727,733] := by decide +kernel

private theorem primePrefix736 : ((List.range 736).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733] := by
  change ((List.range (704+32)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733]
  rw [List.range_add,List.filter_append,primePrefix704,segment704] <;> rfl

private theorem segment736 : (((List.range 28).map (736+·)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[739,743,751,757,761] := by decide +kernel

private theorem primePrefix764 : ((List.range 764).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761] := by
  change ((List.range (736+28)).filter (fun p => decide (7 ≤ p  ∧  p.Prime)))=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761]
  rw [List.range_add,List.filter_append,primePrefix736,segment736] <;> rfl

theorem weights_eq_paged : weights = FourthPaged.weights := by
  unfold weights FourthPaged.weights
  rw [show primeList = FourthAssembly.bigList from primePrefix764.symm]
  rfl

abbrev answer := evaluate 340250525752 75 weights choices

theorem nativeAnswer_eq : answer = FourthAssembly.finiteCount := by
  rw [answer,evaluate_eq,← FourthPaged.answer_eq]
  have primeList_eq : primeList=FourthAssembly.bigList := primePrefix764.symm
  unfold FourthPaged.answer weights FourthPaged.weights
  rw [primeList_eq] <;> rfl

end FourthNative
end

section
namespace FourthWindow

@[simp] theorem expand_empty : expanded empty = 0 := rfl
@[simp] theorem expand_shift (x : Window) (w : ℕ) : expanded (shift x w) = expanded x <<< w := by
  simp [expanded,shift,Nat.shiftLeft_add]

@[simp] theorem expand_union (x y : Window) : expanded (union x y) = expanded x ||| expanded y := by
  by_cases zeroX : x.bits=0
  · simp [union,zeroX,expanded]
  by_cases zeroY : y.bits=0
  · simp [union,zeroX,zeroY,expanded]
  simp only [union,zeroX,zeroY,if_false,expanded,Nat.shiftLeft_or_distrib,← Nat.shiftLeft_add]
  have a : x.offset - min x.offset y.offset + min x.offset y.offset = x.offset := Nat.sub_add_cancel (min_le_left ..)
  have b : y.offset - min x.offset y.offset + min x.offset y.offset = y.offset := Nat.sub_add_cancel (min_le_right ..)
  rw [a,b]

theorem trim_bit (x n q : ℕ) (h : q < n) : (trim x n).testBit q = x.testBit q := by
  unfold trim
  split
  · rfl
  · simp [Nat.one_shiftLeft,Nat.testBit_mod_two_pow,h]

theorem crop_bit (x : Window) (n q : ℕ) (h : q < n) : (expanded (crop x n)).testBit q = (expanded x).testBit q := by
  simp only [expanded,crop,Nat.testBit_shiftLeft]
  by_cases b : x.offset ≤ q
  · simp [b, trim_bit x.bits (n-x.offset) (q-x.offset) (by omega)]
  · simp [b]

theorem before_get (c w : ℕ) (after : List ℕ) (k : ℕ) (hk : k ≤ c) :
    limit (before c w after) k = max (limit after k) (limit after (k+1)-w) := by
  have h : k < c+1 := by omega
  simp [limit,before,List.getElem?_range h]

theorem run_correct (c d : ℕ) (ws : List ℕ) (after : List ℕ) (k q : ℕ)
    (cd : c ≤ d) (hk : k ≤ c) (hq : q < limit after k) :
    (expanded (row (run c ws after) k)).testBit q = (FourthQuotientCount.lookup (FourthPaged.dense d ws) k).testBit q := by
  induction ws generalizing after k q with
  | nil => cases k <;> simp [run, FourthPaged.dense, row, FourthQuotientCount.lookup,expanded,empty]
  | cons w ws ih =>
    have h1 : k < c+1 := by omega
    have h2 : k < d+1 := by omega
    have old := ih (before c w after) k q hk (by rw [before_get _ _ _ _ hk]; omega)
    simp only [run,row,List.getElem?_map,List.getElem?_range h1,Option.map_some,Option.getD_some,
      FourthPaged.dense,FourthPaged.denseUp,FourthQuotientCount.lookup,List.getElem?_range h2]
    cases k with
    | zero =>
      change (expanded (crop _ _)).testBit q = _
      rw [crop_bit _ _ _ hq]
      exact old
    | succ k =>
      rw [next,expand_union, Nat.testBit_lor, crop_bit _ _ _ hq, crop_bit _ _ _ hq, expand_shift]
      change _ = (FourthQuotientCount.lookup (FourthPaged.dense d ws) (k+1) ||| FourthQuotientCount.lookup (FourthPaged.dense d ws) k <<< w).testBit q
      rw [Nat.testBit_lor,old,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
      by_cases bound : w ≤ q
      · have hk' : k ≤ c := by omega
        have hq' : q-w < limit (before c w after) k := by rw [before_get _ _ _ _ hk'];omega
        simp [bound,ih _ k (q-w) hk' hq']
      · simp [bound]

end FourthWindow
end

section
namespace FourthPaged

universe u


@[simp] theorem forceNat_eq {β : Type u} (x : ℕ) (cont : ℕ → β) : forceNat x cont = cont x := by
  cases x <;> rfl


@[simp] theorem forceChunk_eq {β : Type u} (x : Chunk) (cont : Chunk → β) : forceChunk x cont = cont x := by
  cases x <;> simp [forceChunk]


theorem forceRowAux_eq {β : Type u} (xs acc : Row) (cont : Row → β) :
    forceRowAux xs acc cont = cont (acc.reverse++xs) := by
  induction xs generalizing acc with
  | nil => simp [forceRowAux]
  | cons x xs ih => simp [forceRowAux,ih,List.append_assoc]


@[simp] theorem forceRow_eq {β : Type u} (xs : Row) (cont : Row → β) : forceRow xs cont=cont xs := by
  simp [forceRow,forceRowAux_eq]


theorem forceTableAux_eq {β : Type u} (xs acc : PGTable) (cont : PGTable → β) :
    forceTableAux xs acc cont = cont (acc.reverse++xs) := by
  induction xs generalizing acc with
  | nil => simp [forceTableAux]
  | cons x xs ih => simp [forceTableAux,ih,List.append_assoc]


theorem strictLevels_eq {β : Type u} (n C : ℕ) (ws : List ℕ) (cont : PGTable → β) :
    strictLevels n C ws cont = cont (levels n C ws) := by
  induction ws generalizing cont with
  | nil => simp [strictLevels,levels,forceTableAux_eq]
  | cons w ws ih => simp [strictLevels,levels,ih,forceTableAux_eq]


theorem strictSum_eq (f : ℕ → ℕ) (xs : List ℕ) (acc : ℕ) :
    strictSum f xs acc = acc+(xs.map f).sum := by
  induction xs generalizing acc with
  | nil => simp [strictSum]
  | cons x xs ih => simp [strictSum,ih,Nat.add_assoc]



theorem strictPaged_eq (bound C : ℕ) (ws : List ℕ) (options : List (ℕ×ℕ)) :
    strictPaged bound C ws options = FourthNative.evaluate bound C ws options := by
  simp only [strictPaged,FourthNative.evaluate,strictLevels_eq,strictSum_eq,Nat.zero_add,forceRow_eq,FourthNative.sumN]

abbrev strictAnswer := strictPaged 340250525752 75 FourthNative.weights FourthNative.choices

theorem strictAnswer_eq : strictAnswer = FourthAssembly.finiteCount := by
  rw [strictAnswer,strictPaged_eq,← FourthNative.answer,FourthNative.nativeAnswer_eq]

end FourthPaged
end

section
namespace FourthWindow

theorem forceNats_eq {β : Type} (xs acc : List ℕ) (cont : List ℕ → β) :
    forceNats xs acc cont = cont (acc.reverse++xs) := by
  induction xs generalizing acc with
  | nil => simp [forceNats]
  | cons x xs ih => simp [forceNats,ih,List.append_assoc]

theorem forceWindows_eq {β : Type} (xs acc : List Window) (cont : List Window → β) :
    forceWindows xs acc cont = cont (acc.reverse++xs) := by
  induction xs generalizing acc with
  | nil => simp [forceWindows]
  | cons x xs ih => simp [forceWindows,ih,List.append_assoc]

theorem strictRun_eq {β : Type} (C : ℕ) (ws : List ℕ) (after : List ℕ) (cont : List Window → β) :
    strictRun C ws after cont = cont (run C ws after) := by
  induction ws generalizing after cont with
  | nil => rfl
  | cons w ws ih => simp [strictRun,run,forceNats_eq,forceWindows_eq,ih]

theorem strictCount_eq (n c : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) :
    strictCount n c ws opts = count n c ws opts := by
  simp [strictCount,count,forceNats_eq,strictRun_eq,forceWindows_eq,row]

end FourthWindow
end

section
namespace FourthWindow
open Finset

def rawMerge (v : ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k,z)::xs => (v k <<< z) ||| rawMerge v xs

theorem need_member (n k z : ℕ) (opts : List (ℕ × ℕ)) (mem : (k,z) ∈ opts) : n-z ≤ need n k opts := by
  induction opts with
  | nil => simp at mem
  | cons o os ih =>
    obtain ⟨j,e⟩ := o
    simp only [List.mem_cons,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩ | mem
    · simp [need]
    · by_cases h : j=k <;> simp [need,h,ih mem]

theorem need_get (n c k : ℕ) (opts : List (ℕ × ℕ)) (hc : k ≤ c) : limit (needs n c opts) k = need n k opts := by
  have h : k < c+1 := by omega
  simp [limit,needs,List.getElem?_range h]

theorem merged_bit (pg : List Window) (v : ℕ → ℕ) (opts : List (ℕ × ℕ)) (n q : ℕ) (bound : q < n)
    (ok : ∀ k z, (k,z) ∈ opts → ∀ t, t < n-z → (expanded (row pg k)).testBit t = (v k).testBit t) :
    (expanded (merged pg opts)).testBit q = (rawMerge v opts).testBit q := by
  induction opts with
  | nil => simp [merged,rawMerge]
  | cons o os ih =>
    obtain ⟨k,z⟩ := o
    have tail := ih (fun a b hab => ok a b (List.mem_cons_of_mem _ hab))
    simp only [merged,rawMerge,expand_union,expand_shift,Nat.testBit_lor,Nat.testBit_shiftLeft,tail]
    by_cases inside : z ≤ q
    · have lt : q-z < n-z := by omega
      simp [inside,ok k z (by simp) (q-z) lt]
    · simp [inside]

theorem run_merged (c d n q : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) (bound : q < n) (cd : c ≤ d)
    (ks : ∀ k z, (k,z) ∈ opts → k ≤ c) :
    (expanded (merged (run c ws (needs n c opts)) opts)).testBit q =
      (rawMerge (FourthQuotientCount.lookup (FourthPaged.dense d ws)) opts).testBit q := by
  apply merged_bit _ _ _ n q bound
  intro k z mem t ht
  have hk := ks k z mem
  apply run_correct _ _ _ _ _ _ cd hk
  rw [need_get _ _ _ _ hk]
  exact lt_of_lt_of_le ht (need_member n k z opts mem)

theorem picks_raw (v : ℕ → ℕ) (r : ℕ) (opts : List (ℕ × ℕ)) :
    rawMerge v (picks r opts) = FourthAssembly.merge v r opts := by
  induction opts with
  | nil => rfl
  | cons o os ih => obtain ⟨k,e⟩ := o; by_cases h : (k+e)%240=r <;> simp [picks,FourthAssembly.merge,rawMerge,h,ih]

theorem missing_eq (x : Window) (n : ℕ) (small : (n+31)/32 < 4294967295) :
    missingCount x n = ∑ q ∈ range n, (if (expanded x).testBit q = false then 1 else 0 : ℕ) := by
  rw [missingCount,FourthNative.bits_eq]
  change min n x.offset + FourthPop.fastCount ((n-x.offset+31)/32) (FourthAssembly.missing x.bits (n-x.offset)) = _
  rw [FourthAssembly.missing_count _ _ _ (by omega) (by omega)]
  by_cases h : x.offset ≤ n
  · rw [min_eq_right h]
    have splitLen : n = x.offset + (n-x.offset) := by omega
    conv_rhs => rw [splitLen, Finset.sum_range_add]
    have left : (∑ q ∈ range x.offset, (if (expanded x).testBit q = false then 1 else 0 : ℕ)) = x.offset := by
      calc
        _ = ∑ _q ∈ range x.offset, (1:ℕ) := by
          apply sum_congr rfl
          intro q hq
          have lo : ¬ x.offset ≤ q := by simpa using mem_range.mp hq
          simp [expanded,Nat.testBit_shiftLeft,lo]
        _ = _ := by simp
    rw [left]
    simp [expanded,Nat.testBit_shiftLeft]
  · have h' : n ≤ x.offset := by omega
    rw [min_eq_left h',Nat.sub_eq_zero_of_le h']
    simp only [range_zero,filter_empty,card_empty,Nat.add_zero]
    symm
    calc
      _ = ∑ _q ∈ range n, (1:ℕ) := by
        apply sum_congr rfl
        intro q hq
        have v := mem_range.mp hq
        have lo : ¬ x.offset ≤ q := by omega
        simp [expanded,Nat.testBit_shiftLeft,lo]
      _ = _ := by simp

end FourthWindow
end

section
namespace FourthWindow

private theorem expand_dense_step (C w : ℕ) (ws : List ℕ) (k : ℕ) (h : k ≤ C) :
    FourthQuotientCount.lookup (FourthPaged.dense C (w::ws)) k = FourthPaged.denseCell w (FourthPaged.dense C ws) k := by
  have hk : k < C+1 := by omega
  simp [FourthPaged.dense,FourthPaged.denseUp,FourthQuotientCount.lookup,List.getElem?_range hk]

theorem filter_dense (C n : ℕ) (ws : List ℕ) (k q : ℕ) (hk : k ≤ C) (hq : q < n) :
    (FourthQuotientCount.lookup (FourthPaged.dense C (ws.filter (fun w => decide (w < n)))) k).testBit q =
      (FourthQuotientCount.lookup (FourthPaged.dense C ws) k).testBit q := by
  induction ws generalizing k q with
  | nil => rfl
  | cons w ws ih =>
    rw [expand_dense_step _ _ _ _ hk]
    by_cases good : w < n
    · simp only [List.filter_cons,decide_eq_true good,Bool.true_eq,if_true,expand_dense_step _ _ _ _ hk]
      cases k with
      | zero => exact ih 0 q hk hq
      | succ k =>
        simp only [FourthPaged.denseCell,Nat.testBit_lor,Nat.testBit_shiftLeft]
        rw [ih (k+1) q hk hq,ih k (q-w) (by omega) (by omega)]
    · simp only [List.filter_cons,decide_eq_false good,Bool.false_eq_true,if_false]
      cases k with
      | zero => exact ih 0 q hk hq
      | succ k =>
        have bound : ¬ w ≤ q := by omega
        simp [FourthPaged.denseCell,Nat.testBit_lor,Nat.testBit_shiftLeft,bound,ih (k+1) q hk hq]

theorem lower_dense (imax C : ℕ) (ws : List ℕ) (k q : ℕ) (hk : k ≤ C) (hq : q < imax)
    (hit : (FourthQuotientCount.lookup (FourthPaged.dense C ws) k).testBit q = true) :
    lower imax (lowers imax C ws) k ≤ q := by
  induction ws generalizing k q with
  | nil =>
    cases k with
    | zero => simp [lowers,lower]
    | succ k => simp [FourthPaged.dense,FourthQuotientCount.lookup] at hit
  | cons w ws ih =>
    have hidx : k < C+1 := by omega
    rw [expand_dense_step _ _ _ _ hk] at hit
    simp only [lowers,lower,lowerNext,List.getElem?_map,List.getElem?_range hidx,Option.map_some,Option.getD_some]
    cases k with
    | zero => exact ih 0 q hk hq hit
    | succ k =>
      simp only [FourthPaged.denseCell,Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hit
      rcases hit with old | ⟨hw,src⟩
      · exact le_trans (min_le_left ..) (ih (k+1) q hk hq old)
      · have v := ih k (q-w) (by omega) (by omega) src
        unfold lower at v
        exact le_trans (min_le_right ..) (by omega)

theorem raw_congr (a b : ℕ → ℕ) (opts : List (ℕ × ℕ)) (n q : ℕ) (hq : q < n)
    (ok : ∀ k z, (k,z) ∈ opts → ∀ t, t < n-z → (a k).testBit t = (b k).testBit t) :
    (rawMerge a opts).testBit q = (rawMerge b opts).testBit q := by
  induction opts with
  | nil => rfl
  | cons o os ih =>
    obtain ⟨k,z⟩ := o
    have tail := ih (fun a b h => ok a b (List.mem_cons_of_mem _ h))
    simp only [rawMerge,Nat.testBit_lor,Nat.testBit_shiftLeft,tail]
    by_cases good : z ≤ q
    · simp [good,ok k z (by simp) (q-z) (by omega)]
    · simp [good]

def prune (n imax : ℕ) (low : List ℕ) (opts : List (ℕ × ℕ)) :=
  opts.filter (fun p => decide (lower imax low p.1 < n-p.2))

theorem prune_eq (imax C n q : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) (hq : q < n) (ni : n ≤ imax)
    (ks : ∀ k z, (k,z) ∈ opts → k ≤ C) :
    (rawMerge (FourthQuotientCount.lookup (FourthPaged.dense C ws)) (prune n imax (lowers imax C ws) opts)).testBit q =
      (rawMerge (FourthQuotientCount.lookup (FourthPaged.dense C ws)) opts).testBit q := by
  induction opts with
  | nil => rfl
  | cons o os ih =>
    obtain ⟨k,z⟩ := o
    have tail := ih (fun a b h => ks a b (List.mem_cons_of_mem _ h))
    by_cases keep : lower imax (lowers imax C ws) k < n-z
    · simp [prune,keep,rawMerge,Nat.testBit_lor,prune] at tail ⊢
      rw [tail]
    · have no : ((FourthQuotientCount.lookup (FourthPaged.dense C ws) k) <<< z).testBit q = false := by
        rw [Nat.testBit_shiftLeft]
        by_cases h : z ≤ q
        · have bit : (FourthQuotientCount.lookup (FourthPaged.dense C ws) k).testBit (q-z) = false := by
            cases e : (FourthQuotientCount.lookup (FourthPaged.dense C ws) k).testBit (q-z) with
            | false => rfl
            | true => have v := lower_dense imax C ws k (q-z) (ks k z (by simp)) (by omega) e; omega
          simp [h,bit]
        · simp [h]
      simp [prune,keep,rawMerge,Nat.testBit_lor,no,prune] at tail ⊢
      exact tail

end FourthWindow
end

section
namespace FourthWindowInputs

abbrev weights : List ℕ := [1397421386, 1368271485, 1325404700, 1269825410, 1242700611, 1202831123, 1163928766, 1113536148, 1052867449, 1006145595, 949950439, 906716613, 875272801, 854769496, 795416501, 785833279, 757602647, 730139562, 712250315, 703429984, 660550758, 611718133, 603850478, 588343089, 565644440, 543609010, 536408990, 515237580, 494699149, 461840496, 442928057, 436754938, 418622279, 401060175, 373025107, 356925699, 311742141, 307000902, 279679019, 266723142, 258339575, 242166869, 234371394, 219346552, 198178383, 191475284, 188188231, 181741270, 169345680, 160473625, 154755766, 146467188, 143779788, 130893217, 128423603, 116595554, 107737340, 103502487, 95408521, 89656928, 85969737, 80653661, 75588028, 69209634, 64697512, 61814515, 60409697, 53741324, 50015053, 42075163, 39991354, 38978966, 37011975, 30708545, 26726033, 25978498, 24530581, 22473252, 21817143, 19934794, 18176960, 16538025, 14055844, 13595036, 12280398, 11458577, 11063491, 10304056, 8258831, 6534330, 6275577, 5781200, 5545264, 4472013, 4277607, 3732271, 3240818, 2941299, 2531555, 2166190, 2053685, 1555421, 1467814, 1227083, 1083936, 679364, 588159, 546165, 468962, 433585, 368872, 261426, 197743, 162292, 118326, 105882, 83963, 57691, 50489, 32877, 20332, 14245, 11774, 7809, 3848, 2947, 1166, 543, 348, 119, 61, 10]
abbrev minima : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1292227193, 1395729680]

theorem weights_eq : FourthPaged.weights = weights := by
  rw [← FourthNative.weights_eq_paged]
  decide +kernel

theorem minima_eq : FourthWindow.lowers 1417710524 75 weights = minima := low132

end FourthWindowInputs
end

section
namespace FourthWindow
open Finset

def missingSum (x n : ℕ) := ∑ q ∈ range n, (if x.testBit q=false then 1 else 0 : ℕ)

theorem missing_congr (x y n : ℕ) (ok : ∀ q < n, x.testBit q = y.testBit q) : missingSum x n = missingSum y n := by
  apply sum_congr rfl
  intro q hq
  rw [ok q (mem_range.mp hq)]

theorem strict_raw (c d n : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) (cd : c ≤ d)
    (ks : ∀ k z, (k,z) ∈ opts → k ≤ c) (small : (n+31)/32 < 4294967295) :
    strictCount n c (ws.filter (fun w => decide (w < n))) opts =
      missingSum (rawMerge (FourthQuotientCount.lookup (FourthPaged.dense d ws)) opts) n := by
  rw [strictCount_eq,count,missing_eq _ _ small]
  apply missing_congr
  intro q hq
  rw [run_merged c d n q _ _ hq cd ks]
  apply raw_congr _ _ _ n q hq
  intro k z mem t ht
  exact filter_dense d n ws k t (le_trans (ks k z mem) cd) (by omega)

def offsets (d : ℕ) (opts : List (ℕ × ℕ)) := opts.map (fun p => (p.1,p.2+d))

theorem offset_merge (v : ℕ → ℕ) (d : ℕ) (opts : List (ℕ × ℕ)) :
    rawMerge v (offsets d opts) = (rawMerge v opts) <<< d := by
  induction opts with
  | nil => simp [offsets,rawMerge]
  | cons o os ih =>
    obtain ⟨k,z⟩ := o
    simp only [offsets,List.map_cons,rawMerge,Nat.shiftLeft_or_distrib,← Nat.shiftLeft_add]
    rw [← ih]
    rfl

theorem offset_missing (v d n : ℕ) : missingSum (v <<< d) (d+n) = d + missingSum v n := by
  unfold missingSum
  rw [sum_range_add]
  have head : (∑ q ∈ range d, (if (v <<< d).testBit q=false then 1 else 0 : ℕ)) = d := by
    calc
      _ = ∑ _q ∈ range d, (1:ℕ) := by
        apply sum_congr rfl
        intro q hq
        have lt := mem_range.mp hq
        have less : ¬ d ≤ q := by omega
        simp [Nat.testBit_shiftLeft,less]
      _ = _ := by simp
  rw [head]
  simp [Nat.testBit_shiftLeft]

theorem picks_member (k z r : ℕ) (opts : List (ℕ × ℕ)) (mem : (k,z) ∈ picks r opts) :
    ∃ e, (k,e) ∈ opts := by
  induction opts with
  | nil => simp [picks] at mem
  | cons o os ih =>
    obtain ⟨j,e⟩ := o
    by_cases h : (j+e)%240=r
    · simp [picks,h] at mem
      rcases mem with ⟨rfl,rfl⟩ | tail
      · exact ⟨e,by simp⟩
      · obtain ⟨a,ma⟩ := ih tail; exact ⟨a,List.mem_cons_of_mem _ ma⟩
    · have tail : (k,z) ∈ picks r os := by simpa [picks,h] using mem
      obtain ⟨a,ma⟩ := ih tail; exact ⟨a,List.mem_cons_of_mem _ ma⟩

theorem prefix_bridge (r n d width c : ℕ) (opts : List (ℕ × ℕ))
    (shape : prune n 1417710524 FourthWindowInputs.minima (picks r FourthAssembly.choices) = offsets d opts)
    (len : n=d+width) (leC : c ≤ 75) (ks : ∀ k z, (k,z) ∈ opts → k ≤ c) (bound : n ≤ 1417710524) :
    missingSum (FourthAssembly.residueRow r) n = d +
      strictCount width c (FourthWindowInputs.weights.filter (fun w => decide (w < width))) opts := by
  let data := FourthQuotientCount.lookup (FourthPaged.dense 75 FourthWindowInputs.weights)
  have ka : ∀ k z, (k,z) ∈ picks r FourthAssembly.choices → k ≤ 75 := by
    intro k z h
    obtain ⟨e,he⟩ := picks_member k z r _ h
    exact ((FourthAssembly.in_choices _ _).mp he).1
  have equal : missingSum (FourthAssembly.residueRow r) n =
      missingSum (rawMerge data (prune n 1417710524 FourthWindowInputs.minima (picks r FourthAssembly.choices))) n := by
    apply missing_congr
    intro q hq
    rw [← FourthWindowInputs.minima_eq,prune_eq _ _ _ _ _ _ hq bound ka,picks_raw]
    rw [← FourthWindowInputs.weights_eq]
    have same := FourthPaged.rowIff r q (by change q ≤ 1417710523; omega)
    exact Bool.eq_iff_iff.mpr same.symm
  rw [equal,shape,offset_merge,len,offset_missing,strict_raw c 75 width _ _ leC ks (by omega)]

end FourthWindow
end

section
namespace FourthWinFast
open FourthWindow

theorem trim_zero (x : ℕ) : trim x 0 = 0 := by
  by_cases h : x=0 <;> simp [trim,h,Nat.mod_one]

@[simp] theorem crop_eq {β : Type} (a : Window) (n : ℕ) (ret : Window → β) : crop a n ret = ret (FourthWindow.crop a n) := by
  obtain ⟨lo,x⟩ := a
  by_cases h : n ≤ lo
  · simp [crop,FourthWindow.crop,h,Nat.sub_eq_zero_of_le h,trim_zero]
  · by_cases t : x >>> (n-lo) = 0
    · simp [crop,FourthWindow.crop,trim,h,t]
    · simp [crop,FourthWindow.crop,trim,h,t,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]

@[simp] theorem unite_eq {β : Type} (a b : Window) (ret : Window → β) : unite a b ret = ret (union a b) := by
  obtain ⟨s,x⟩ := a; obtain ⟨t,y⟩ := b
  by_cases l : x=0
  · simp [unite,union,l]
  by_cases r : y=0
  · simp [unite,union,l,r]
  by_cases eq : s ≤ t
  · simp [unite,union,l,r,eq,min_eq_left eq]
  · simp [unite,union,l,r,eq,min_eq_right (by omega : t ≤ s)]

@[simp] theorem cell_eq {β : Type} (w : ℕ) (old : List Window) (after : List ℕ) (k : ℕ) (ret : Window → β) :
    cell w old after k ret = ret (next w old after k) := by
  cases k <;> simp [cell,next]

theorem build_eq {β : Type} (w : ℕ) (old : List Window) (after : List ℕ) (inds : List ℕ) (acc : List Window) (ret : List Window → β) :
    build w old after inds acc ret = ret (acc.reverse ++ inds.map (next w old after)) := by
  induction inds generalizing acc with
  | nil => simp [build]
  | cons i is ih => simp [build,ih,List.append_assoc]

theorem table_eq {β : Type} (c : ℕ) (ws after : List ℕ) (ret : List Window → β) :
    table c ws after ret = ret (run c ws after) := by
  induction ws generalizing after ret with
  | nil => rfl
  | cons w ws ih => simp [table,run,forceNats_eq,ih,build_eq]

theorem pop_eq (l x : ℕ) : pop l x = FourthNative.countBits ((l+31)/32) (FourthNative.missing x l) := by
  simp [pop,FourthNative.countBits,FourthNative.sumN,FourthPaged.strictSum_eq]

theorem count_eq (n c : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) : count n c ws opts = FourthWindow.strictCount n c ws opts := by
  simp [count,FourthWindow.strictCount_eq,FourthWindow.count,forceNats_eq,table_eq,forceWindows_eq,row,pop_eq,missingCount]

end FourthWinFast
end

section
namespace FourthWindowCheckpoint
open FourthWindow

@[simp] theorem unpack_pack (xs : List Window) : unpack (pack xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a; simp only [pack,unpack,List.map_cons,List.cons.injEq,true_and] at ih ⊢; exact ih

theorem strictFrom_eq {β : Type} (c : ℕ) (old : List Window) (ws after : List ℕ) (ret : List Window → β) :
    strictFrom c old ws after ret = ret (runFrom c old ws after) := by
  induction ws generalizing after ret with
  | nil => rfl
  | cons w ws ih => simp [strictFrom,runFrom,forceNats_eq,ih,FourthWinFast.build_eq]

theorem append_run (c : ℕ) (more prev after : List ℕ) :
    run c (more ++ prev) after = runFrom c (run c prev (fronts c more after)) more after := by
  induction more generalizing after with
  | nil => rfl
  | cons w more ih => simp only [List.cons_append,run,runFrom,fronts,ih]

theorem join (c : ℕ) (prev more before after : List ℕ) (old : Saved)
    (prior : old = pack (run c prev before)) (bounds : fronts c more after = before) :
    advance c old more after = pack (run c (more ++ prev) after) := by
  rw [advance,strictFrom_eq,prior,unpack_pack,append_run,bounds]

theorem complete (n c : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) (s : Saved)
    (last : s = pack (run c ws (needs n c opts))) :
    FourthWindow.strictCount n c ws opts = finish n s opts := by
  rw [last,strictCount_eq]
  simp [finish,unpack_pack,forceWindows_eq,FourthWinFast.pop_eq,count,row,missingCount]

end FourthWindowCheckpoint
end

section
namespace FourthWindowWitness
open FourthWindowCheckpoint FourthWindow

def weights : List Segment → List ℕ
  | [] => []
  | (w,_)::rest => weights rest ++ w

def compatible (c : ℕ) : List ℕ → List Segment → List ℕ → Bool
  | now, [], final => decide (now=final)
  | now,(w,nxt)::rest,final => decide (fronts c w nxt=now) && compatible c nxt rest final

theorem checkedHead {c : ℕ} {a b f ws : List ℕ} {rest : List Segment}
    (one : fronts c ws b = a) (more : compatible c b rest f=true) :
    compatible c a ((ws,b)::rest) f=true := by simp [compatible,one,more]

theorem checkedNil {c : ℕ} {a f : List ℕ} (eq : a=f) : compatible c a [] f=true := by simp [compatible,eq]

theorem checked {c : ℕ} {a out : Saved} {ss : List Segment} (ch : Chain c a ss out)
    (prev before final : List ℕ) (prior : a=pack (run c prev before)) (ok : compatible c before ss final = true) :
    out=pack (run c (weights ss ++ prev) final) := by
  induction ch generalizing prev before with
  | nil s =>
    simp only [compatible,decide_eq_true_eq] at ok
    simpa [weights,← ok] using prior
  | @step a b z w h ts bit tail ih =>
    have good := Bool.and_eq_true_iff.mp ok
    have boundary : fronts c w h = before := of_decide_eq_true good.1
    have bValid : b=pack (run c (w ++ prev) h) := bit.symm.trans (join c prev w before h a prior boundary)
    simpa [weights,List.append_assoc] using ih (w++prev) h bValid good.2

theorem sound (n c ans : ℕ) (opts : List (ℕ × ℕ)) (steps : List Segment) (start : List ℕ)
    (ok : compatible c start steps (needs n c opts)=true) (data : Accepted n c opts steps ans) :
    strictCount n c (weights steps) opts = ans := by
  obtain ⟨out,ch,value⟩ := data
  have initial : seed = pack (run c [] start) := rfl
  have finest := checked ch [] start (needs n c opts) initial ok
  exact (complete n c (weights steps) opts out (by simpa using finest)).trans value

end FourthWindowWitness
end

section
namespace FourthScalarShape
open FourthWindowWitness FourthWindowCheckpoint

def weights : List Segment → List Nat
  | [] => []
  | (w,_)::rest => weights rest ++ w

def compatible (c : Nat) : List Nat → List Segment → List Nat → Bool
  | now,[],final => decide (now=final)
  | now,(w,nxt)::rest,final => decide (fronts c w nxt=now) && compatible c nxt rest final

theorem checkedHead {c : Nat} {a b f ws : List Nat} {rest : List Segment}
    (one : fronts c ws b = a) (more : compatible c b rest f=true) :
    compatible c a ((ws,b)::rest) f=true := by simp [compatible,one,more]

theorem checkedNil {c : Nat} {a f : List Nat} (eq : a=f) : compatible c a [] f=true := by simp [compatible,eq]

end FourthScalarShape
end

section
namespace FourthWindowWitness
open FourthWindowCheckpoint FourthWindow

theorem shape_eq (c : ℕ) (a : List ℕ) (ss : List Segment) (f : List ℕ) :
    FourthScalarShape.compatible c a ss f = compatible c a ss f := by
  induction ss generalizing a with
  | nil => rfl
  | cons t ts ih => cases t; simp only [FourthScalarShape.compatible,compatible,ih]

theorem weights_eq (ss : List Segment) : FourthScalarShape.weights ss = weights ss := by
  induction ss with
  | nil => rfl
  | cons t ts ih => cases t; simp only [FourthScalarShape.weights,weights,ih]

theorem public_sound (n c ans : ℕ) (opts : List (ℕ × ℕ)) (steps : List Segment) (ws start : List ℕ)
    (shape : FourthScalarShape.compatible c start steps (needs n c opts)=true)
    (same : FourthScalarShape.weights steps=ws) (data : Accepted n c opts steps ans) :
    strictCount n c ws opts = ans := by
  rw [shape_eq] at shape
  rw [weights_eq] at same
  rw [← same]
  exact sound n c ans opts steps start shape data

end FourthWindowWitness
end

section
namespace FourthOverlay
open Finset FourthWindow FourthWindowCheckpoint FourthWindowWitness

def single (n k z : ℕ) (ws : List ℕ) :=
  merged (run k ws (needs n k [(k,z)])) [(k,z)]

theorem separate (n small big z : ℕ) (ws : List ℕ) (order : small≤big) (bound : (n+31)/32<4294967295) :
    strictCount n big ws [(small,z),(big,0)] =
      missingCount (union (single n small z ws) (single n big 0 ws)) n := by
  rw [strictCount_eq,count,missing_eq _ _ bound,missing_eq _ _ bound]
  apply sum_congr rfl
  intro q mem
  have h := mem_range.mp mem
  have a := run_merged big big n q ws [(small,z),(big,0)] h (le_refl _) (by
    intro k zz p
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at p
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega)
  have l := run_merged small big n q ws [(small,z)] h order (by
    intro k zz p; have eq := List.mem_singleton.mp p; cases eq; rfl)
  have r := run_merged big big n q ws [(big,0)] h (le_refl _) (by
    intro k zz p; have eq := List.mem_singleton.mp p; cases eq; rfl)
  simp only [single]
  simp only [a,expand_union,Nat.testBit_lor,l,r]
  simp [rawMerge,Nat.testBit_lor]

theorem saved_correct (c n : ℕ) (opts : List (ℕ × ℕ)) (steps : List Segment) (ws st : List ℕ) (out : Saved)
    (shape : FourthScalarShape.compatible c st steps (needs n c opts)=true)
    (same : FourthScalarShape.weights steps=ws) (trace : Chain c seed steps out) :
    out = pack (run c ws (needs n c opts)) := by
  rw [shape_eq] at shape
  rw [FourthWindowWitness.weights_eq] at same
  have init : seed=pack (run c [] st) := rfl
  have h := checked trace [] st (needs n c opts) init shape
  simpa [same] using h

theorem add_positions (base withMore n : ℕ) (positions : Finset ℕ)
    (sub : positions ⊆ range n)
    (hit : ∀ q<n, withMore.testBit q=true ↔ base.testBit q=true ∨ q∈positions) :
    missingSum base n = missingSum withMore n + (positions.filter (fun q => base.testBit q=false)).card := by
  let p : ℕ → Prop := fun q => q∈positions ∧ base.testBit q=false
  have counts : missingSum base n = missingSum withMore n + ∑ q ∈ range n, (if p q then 1 else 0 : ℕ) := by
    unfold missingSum
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro q hq
    have eq := hit q (mem_range.mp hq)
    by_cases b : base.testBit q=true
    · have m := eq.mpr (Or.inl b)
      simp [p,b,m]
    · have bf := Bool.eq_false_of_not_eq_true b
      by_cases pos : q∈positions
      · have m := eq.mpr (Or.inr pos)
        simp [p,bf,m,pos]
      · have notHit : ¬withMore.testBit q=true := fun h => (eq.mp h).elim b pos
        have mf := Bool.eq_false_of_not_eq_true notHit
        simp [p,bf,mf,pos]
  rw [counts]
  congr 1
  have sets : (range n).filter p = positions.filter (fun q => base.testBit q=false) := by
    ext x
    simp only [mem_filter,mem_range,p]
    constructor
    · rintro ⟨_,h⟩;exact h
    · rintro ⟨h,hb⟩;exact ⟨mem_range.mp (sub h),h,hb⟩
  rw [←sets,Finset.sum_boole]
  rfl

end FourthOverlay
end

section
namespace FourthStreamed.Win071Fine.Bounds
open FourthWindowCheckpoint FourthWindow

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link1 : fronts c w1 h1 = initial := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link2 : fronts c w2 h2 = h1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link3 : fronts c w3 h3 = h2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link4 : fronts c w4 h4 = h3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link5 : fronts c w5 h5 = h4 := by decide +kernel
end FourthStreamed.Win071Fine.Bounds
end

section
namespace FourthStreamed.Win071Fine.Bounds
open FourthWindowCheckpoint FourthWindow

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link6 : fronts c w6 h6 = h5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link7 : fronts c w7 h7 = h6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link8 : fronts c w8 h8 = h7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link9 : fronts c w9 h9 = h8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link10 : fronts c w10 h10 = h9 := by decide +kernel
end FourthStreamed.Win071Fine.Bounds
end

section
namespace FourthStreamed.Win071Fine.Bounds
open FourthWindowCheckpoint FourthWindow

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link11 : fronts c w11 h11 = h10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link12 : fronts c w12 h12 = h11 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link13 : fronts c w13 h13 = h12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link14 : fronts c w14 h14 = h13 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link15 : fronts c w15 h15 = h14 := by decide +kernel
end FourthStreamed.Win071Fine.Bounds
end

section
namespace FourthStreamed.Win071Fine.Bounds
open FourthWindowCheckpoint FourthWindow

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link16 : fronts c w16 h16 = h15 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link17 : fronts c w17 h17 = h16 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link18 : fronts c w18 h18 = h17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link19 : fronts c w19 h19 = h18 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link20 : fronts c w20 h20 = h19 := by decide +kernel
end FourthStreamed.Win071Fine.Bounds
end

section
namespace FourthStreamed.Win071Fine.Bounds
open FourthWindowCheckpoint FourthWindow

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link21 : fronts c w21 h21 = h20 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link22 : fronts c w22 h22 = h21 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link23 : fronts c w23 h23 = h22 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link24 : fronts c w24 h24 = h23 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link25 : fronts c w25 h25 = h24 := by decide +kernel
end FourthStreamed.Win071Fine.Bounds
end

section
namespace FourthStreamed.Win071Fine.Bounds
open FourthWindowCheckpoint FourthWindow

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link26 : fronts c w26 h26 = h25 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link27 : fronts c w27 h27 = h26 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link28 : fronts c w28 h28 = h27 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link29 : fronts c w29 h29 = h28 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link30 : fronts c w30 h30 = h29 := by decide +kernel
end FourthStreamed.Win071Fine.Bounds
end

section
namespace FourthStreamed.Win071Fine.Bounds
open FourthWindowCheckpoint FourthWindow

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link31 : fronts c w31 h31 = h30 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link32 : fronts c w32 h32 = h31 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link33 : fronts c w33 h33 = h32 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link34 : fronts c w34 h34 = h33 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link35 : fronts c w35 h35 = h34 := by decide +kernel
end FourthStreamed.Win071Fine.Bounds
end

section
namespace FourthStreamed.Win071Fine.Bounds
open FourthWindowCheckpoint FourthWindow

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link36 : fronts c w36 h36 = h35 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link37 : fronts c w37 h37 = h36 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link38 : fronts c w38 h38 = h37 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link39 : fronts c w39 h39 = h38 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link40 : fronts c w40 h40 = h39 := by decide +kernel
end FourthStreamed.Win071Fine.Bounds
end

section
namespace FourthStreamed.Win071Fine.Bounds
open FourthWindowCheckpoint FourthWindow

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link41 : fronts c w41 h41 = h40 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link42 : fronts c w42 h42 = h41 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link43 : fronts c w43 h43 = h42 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link44 : fronts c w44 h44 = h43 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link45 : fronts c w45 h45 = h44 := by decide +kernel
end FourthStreamed.Win071Fine.Bounds
end

section
namespace FourthStreamed.Win071Fine.Bounds
open FourthWindowCheckpoint FourthWindow

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link46 : fronts c w46 h46 = h45 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link47 : fronts c w47 h47 = h46 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link48 : fronts c w48 h48 = h47 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link49 : fronts c w49 h49 = h48 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link50 : fronts c w50 h50 = h49 := by decide +kernel
end FourthStreamed.Win071Fine.Bounds
end

section
namespace FourthStreamed.Win071Fine.Bounds
open FourthWindowCheckpoint FourthWindow

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link51 : fronts c w51 h51 = h50 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link52 : fronts c w52 h52 = h51 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link53 : fronts c w53 h53 = h52 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link54 : fronts c w54 h54 = h53 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link55 : fronts c w55 h55 = h54 := by decide +kernel
end FourthStreamed.Win071Fine.Bounds
end

section
namespace FourthStreamed.Win071Fine.Bounds
open FourthWindowCheckpoint FourthWindow

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link56 : fronts c w56 h56 = h55 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link57 : fronts c w57 h57 = h56 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem link58 : fronts c w58 h58 = h57 := by decide +kernel
end FourthStreamed.Win071Fine.Bounds
end

section
namespace FourthStreamed.Win071Fine.Bounds
open FourthWindowCheckpoint FourthWindow FourthScalarShape

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem terminal : h58 = needs n c options := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem shape : compatible c initial steps (needs n c options)=true := by
  exact checkedHead link1 (checkedHead link2 (checkedHead link3 (checkedHead link4 (checkedHead link5 (checkedHead link6 (checkedHead link7 (checkedHead link8 (checkedHead link9 (checkedHead link10 (checkedHead link11 (checkedHead link12 (checkedHead link13 (checkedHead link14 (checkedHead link15 (checkedHead link16 (checkedHead link17 (checkedHead link18 (checkedHead link19 (checkedHead link20 (checkedHead link21 (checkedHead link22 (checkedHead link23 (checkedHead link24 (checkedHead link25 (checkedHead link26 (checkedHead link27 (checkedHead link28 (checkedHead link29 (checkedHead link30 (checkedHead link31 (checkedHead link32 (checkedHead link33 (checkedHead link34 (checkedHead link35 (checkedHead link36 (checkedHead link37 (checkedHead link38 (checkedHead link39 (checkedHead link40 (checkedHead link41 (checkedHead link42 (checkedHead link43 (checkedHead link44 (checkedHead link45 (checkedHead link46 (checkedHead link47 (checkedHead link48 (checkedHead link49 (checkedHead link50 (checkedHead link51 (checkedHead link52 (checkedHead link53 (checkedHead link54 (checkedHead link55 (checkedHead link56 (checkedHead link57 (checkedHead link58 (checkedNil terminal))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem sequence : FourthScalarShape.weights steps=inputs := by decide +kernel
end FourthStreamed.Win071Fine.Bounds
end

section
namespace Fourth152High
open FourthWindow FourthWindowWitness FourthWindowCheckpoint FourthOverlay FourthStreamed.Win071Fine
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem exact_state : S058.state=pack (run 55 (FourthWindowInputs.weights.filter (fun w => decide (w<388418762))) (needs 388418762 55 [(55,0)])) := by
  have done : steps.take 58=steps := by decide +kernel
  have state := saved_correct c n options steps inputs initial S058.state Bounds.shape Bounds.sequence (done ▸ S058.trace)
  have weights : FourthWindowInputs.weights.filter (fun w => decide (w<388418762))=inputs := by decide +kernel
  rw [weights]
  exact state
end Fourth152High
end

open Finset FourthRep FourthWindow FourthWindowCheckpoint
open scoped Classical

private theorem lower_weight {k q t : ℕ} (rep : Reach k q)
    (small_card : (primes t).card ≤ k) :
    (∑ p ∈ primes t, weight p) ≤ q := by
  obtain ⟨s,hs,card,sum⟩ := rep
  have left : ∀ p ∈ primes t, weight p≤weight t := by
    intro p hp
    have range := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    exact Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 4)
  have right : ∀ p ∈ s \ primes t, weight t≤weight p := by
    intro p hp
    have present := Finset.mem_sdiff.mp hp
    have good := (Finset.mem_filter.mp (hs present.1)).2
    have ge : t≤p := by
      by_contra! h
      exact present.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,good⟩)
    exact Nat.div_le_div_right (Nat.pow_le_pow_left ge 4)
  have compared := minimum_sum (primes t) s weight (weight t) left right (by simpa only [card] using small_card)
  simpa only [sum] using compared

set_option maxRecDepth 10000 in
private theorem first69 : (primes 367).card=69 ∧
    (∑ p ∈ primes 367, weight p)=864950318 := by decide +kernel

private theorem no_large {k q : ℕ} (size : 69≤k) (below : q<716306294) : ¬ Reach k q := by
  intro yes
  have need := lower_weight (t:=367) yes (by rw [first69.1]; exact size)
  rw [first69.2] at need
  omega
set_option maxRecDepth 10000 in
private theorem class71 (q : ℕ) (inside : q<388418762) :
    BRep (240*q+71) ↔ Reach 55 q := by
  have bound : 240*q+71≤B := by change 240*q+71≤340250525752; omega
  rw [rep_iff bound]
  constructor
  · rintro ⟨e,he,k,hk,t,ht,eq,hit⟩
    simp only [offsets,Finset.mem_insert,Finset.mem_singleton] at he
    have shape : (k=55 ∧ t=q) ∨ (69≤k ∧ t≤q) := by
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    rcases shape with ⟨rfl,rfl⟩ | ⟨size,below⟩
    · exact hit
    · exact (no_large size (by omega) hit).elim
  · intro hit
    exact ⟨16,by decide,55,by decide,q,(by change q≤1417710523; omega),by omega,hit⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem high_bit (q : ℕ) (inside : q<388418762) :
    (expanded FourthLight152.win).testBit q=true ↔ FourthRep.Reach 55 q := by
  rw [FourthLight152.win, Fourth152High.exact_state, unpack_pack,
    run_merged 55 75 388418762 q _ [(55,0)] inside (by decide) (by
      intro k z h
      have e := List.mem_singleton.mp h
      cases e
      decide)]
  simp only [rawMerge, Nat.shiftLeft_zero, Nat.or_zero]
  rw [filter_dense 75 388418762 FourthWindowInputs.weights 55 q (by decide) inside,
    ← FourthWindowInputs.weights_eq]
  have cap : q≤FourthRep.B/240 := by change q≤1417710523; omega
  rw [FourthPaged.dense_limited 75 (FourthRep.B/240) FourthPaged.weights 55 q (by decide) cap]
  have cell : FourthPaged.limited 75 (FourthRep.B/240) FourthPaged.weights = FourthAssembly.table := by
    unfold FourthPaged.weights FourthAssembly.table
    exact FourthPaged.limited_eq _
  rw [cell]
  exact FourthAssembly.cell (by decide) cap

private theorem same_candidates :
    (FourthLight152.gaps.filter (fun q => decide (q+2<388418762))).toFinset =
      ([239705649,239924439,240016766,240364970,240656833,241356883,241520868,242880314,243550777,244106786,244440574,244631467,245164264,245879896,246094278,246296389,247013456,247371000,247572625,248002210,248015249,248208131,248329953,248645008,249881951,251700996,251842442,251917966,252750746,252933604,252949227,253749331,254000501,254364732,254678647,254880862,255183871,255588971,256218899,256992854,257138701,257432433,257651954,257905220,258009532,258221913,259138543,259246391,259321908,259749777,260015668,260107577,260707697,260951875,262157260,263008977,263649088,263754427,263875535,264260296,264432455,264869219,265336865,265609358,266126131,267550765,271046543,272254019,272494886,273936924,274867711,274947560,276394171,277555435,278225313,279306401,279403827,279835475,281217926,281368637,281541612,281727847,283575060,284822578,284916843,286167142,286339991,286827558,287066534,287444301,287666627,287753168,288318707,290834142,291343846,292303207,293145295,293784921,293951816,296209824,296391044,296967321,297117029,297440131,297852075,298297339,298446463,300821652,300826814,301448187,305397406,305724602,308450572,309558224,313874796,317820140,319283238,319721793,320643714,322339317,322421971,322662328,323544328,326724048,326833482,326864292,327126749,329594214,329747679,337484005,340035528,341276144,342001228,342235193,342458630,347021481,348676316,348818823,350988574,351468664,351531194,353878006,356349228,356806239,357074850,357536128,360829873,360858019,361355082,364157951,368715011,369846803,370364164,371922384,373822151,374378759,374516975,374760959,381466541,381568500,382579718,383597111] : List ℕ).toFinset := by decide +kernel

private theorem distinct_candidates : FourthLight152.gaps.Nodup := by decide +kernel

private theorem hit_iff (x : Window) (q : ℕ) :
    FourthLight152.hit x q=true ↔ q+2<388418762 ∧ (expanded x).testBit (q+2)=true := by
  simp [FourthLight152.hit,expanded,Nat.testBit_shiftLeft]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1.H3 := by
  change (([239705649,239924439,240016766,240364970,240656833,241356883,241520868,242880314,243550777,244106786,244440574,244631467,245164264,245879896,246094278,246296389,247013456,247371000,247572625,248002210,248015249,248208131,248329953,248645008,249881951,251700996,251842442,251917966,252750746,252933604,252949227,253749331,254000501,254364732,254678647,254880862,255183871,255588971,256218899,256992854,257138701,257432433,257651954,257905220,258009532,258221913,259138543,259246391,259321908,259749777,260015668,260107577,260707697,260951875,262157260,263008977,263649088,263754427,263875535,264260296,264432455,264869219,265336865,265609358,266126131,267550765,271046543,272254019,272494886,273936924,274867711,274947560,276394171,277555435,278225313,279306401,279403827,279835475,281217926,281368637,281541612,281727847,283575060,284822578,284916843,286167142,286339991,286827558,287066534,287444301,287666627,287753168,288318707,290834142,291343846,292303207,293145295,293784921,293951816,296209824,296391044,296967321,297117029,297440131,297852075,298297339,298446463,300821652,300826814,301448187,305397406,305724602,308450572,309558224,313874796,317820140,319283238,319721793,320643714,322339317,322421971,322662328,323544328,326724048,326833482,326864292,327126749,329594214,329747679,337484005,340035528,341276144,342001228,342235193,342458630,347021481,348676316,348818823,350988574,351468664,351531194,353878006,356349228,356806239,357074850,357536128,360829873,360858019,361355082,364157951,368715011,369846803,370364164,371922384,373822151,374378759,374516975,374760959,381466541,381568500,382579718,383597111] : List ℕ).toFinset.filter (fun q => FourthRep.BRep (240*(q+2)+71))).card=31
  have sets : (([239705649,239924439,240016766,240364970,240656833,241356883,241520868,242880314,243550777,244106786,244440574,244631467,245164264,245879896,246094278,246296389,247013456,247371000,247572625,248002210,248015249,248208131,248329953,248645008,249881951,251700996,251842442,251917966,252750746,252933604,252949227,253749331,254000501,254364732,254678647,254880862,255183871,255588971,256218899,256992854,257138701,257432433,257651954,257905220,258009532,258221913,259138543,259246391,259321908,259749777,260015668,260107577,260707697,260951875,262157260,263008977,263649088,263754427,263875535,264260296,264432455,264869219,265336865,265609358,266126131,267550765,271046543,272254019,272494886,273936924,274867711,274947560,276394171,277555435,278225313,279306401,279403827,279835475,281217926,281368637,281541612,281727847,283575060,284822578,284916843,286167142,286339991,286827558,287066534,287444301,287666627,287753168,288318707,290834142,291343846,292303207,293145295,293784921,293951816,296209824,296391044,296967321,297117029,297440131,297852075,298297339,298446463,300821652,300826814,301448187,305397406,305724602,308450572,309558224,313874796,317820140,319283238,319721793,320643714,322339317,322421971,322662328,323544328,326724048,326833482,326864292,327126749,329594214,329747679,337484005,340035528,341276144,342001228,342235193,342458630,347021481,348676316,348818823,350988574,351468664,351531194,353878006,356349228,356806239,357074850,357536128,360829873,360858019,361355082,364157951,368715011,369846803,370364164,371922384,373822151,374378759,374516975,374760959,381466541,381568500,382579718,383597111] : List ℕ).toFinset.filter (fun q => FourthRep.BRep (240*(q+2)+71))) =
      (FourthLight152.gaps.filter (FourthLight152.hit FourthLight152.win)).toFinset := by
    rw [← same_candidates]
    ext q
    simp only [Finset.mem_filter,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,hit_iff]
    constructor
    · rintro ⟨⟨gap,inside⟩,rep⟩
      exact ⟨gap,inside,(high_bit (q+2) inside).mpr ((class71 (q+2) inside).mp rep)⟩
    · rintro ⟨gap,inside,hit⟩
      exact ⟨⟨gap,inside⟩,(class71 (q+2) inside).mpr ((high_bit (q+2) inside).mp hit)⟩
  rw [sets, List.toFinset_card_of_nodup (distinct_candidates.filter _)]
  exact FourthLight152.filled
