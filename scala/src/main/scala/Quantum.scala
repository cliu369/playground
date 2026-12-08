// https://eprint.iacr.org/2025/1091.pdf
package Quantum
import scala.math.{pow, sqrt}

type BitVector = Vector[Boolean]

extension (x: Double)
  def ~=(y: Double, precision: Double = 1e-6): Boolean = 
    (x - y).abs < precision
  
extension (b: BitVector)
  // apply the given boolean function to the bit at position i
  def change(i: Int, f: Boolean => Boolean): BitVector =
    b.updated(i, f(b(i)))

  def show: String = 
    b.foldLeft("")((str, b) => str + s"${if b then 1 else 0}")
end extension

// complex number
case class C(val a: Double, val b: Double):
  def conj: C =
    C(a, 0.0 - b)

  def +(other: C): C = 
    C(a + other.a, b + other.b)

  def -(other: C): C = 
    C(a - other.a, b - other.b)

  def *(other: C): C = 
    C(a * other.a - b * other.b, a * other.b + b * other.a)

  def /(other: C): C =
    assert(other != C(0, 0))
    val den = pow(other.a, 2) + pow(other.b, 2)
    val real: Double = (a * other.a + b * other.b) / den
    val imagine: Double = (b * other.a - a * other.b) / den
    C(real, imagine)

  def mod: Double = 
    sqrt(pow(a, 2) + pow(b, 2)) 
  
  override def toString() = s"$a + ${b}i"
end C

// quantum state
type State = Set[(BitVector, C)]

extension (s: State) 
  def normalize: Double =
    s.foldLeft(0.0)((s, q) => s + pow(q._2.mod, 2))  

  def ampWF: Boolean = 
    s.normalize ~= 1.0

  def show: String = 
    val str: StringBuilder = new StringBuilder()
    for (b, a) <- s do 
      str ++= s"${b.show} -> $a\n"
    str.toString()
  end show

  // QUANTUM GATES
  def NOT(j: Int): State = s.map((b, a) => (b.change(j, !_), a))

  def CX(j: Int, k: Int): State = 
    s.map((b, a) => (if b(j) then b.change(k, !_) else b, a))

  def S(j: Int): State = 
    s.map((b, a) => (b, if b(j) then a * C(0, 1) else a))

  def T(j: Int): State = 
    s.map((b, a) => (b, if b(j) then a * C(1 / sqrt(2), 1 / sqrt(2)) else a))

  def Hadamard(j: Int): State =
    s.toVector.flatMap((b, a) => 
      val multiplier = C(1 - 2 * (if b(j) then 1 else 0), 0)
      Set(
        (b.updated(j, false), a / C(sqrt(2), 0)),
        (b.updated(j, true), (a * multiplier) / C(sqrt(2), 0))
      )
    ).groupMapReduce(_._1)(_._2)(_ + _).toSet

  // measurement
  def born(j: Int, outcome: Boolean): Double = 
    s.iterator
     .filter((b, _) => b(j) == outcome)
     .map((_, a) => pow(a.mod, 2))
     .sum

  // measures qubit j in state s at the given outcome (0 or 1)
  def measure(j: Int, outcome: Boolean): (Double, State) = 
    val p = s.born(j, outcome)
    (p, s.map((b, a) => 
      (b, if b(j) == outcome then a * C(pow(p, -0.5), 0) else C(0, 0)))
    ) 

  def evalBoolean(f: Boolean => Boolean): State =
    s.map((b, a) => (Vector(b(0), b(1) ^ f(b(0))), a))
end extension

// should add other well-formedness conditions
def mkState(elems: (BitVector, C)*): State = 
  val res = elems.toSet
  if res.ampWF then res else 
    assert(false, s"Ill-formed state:\n ${res.show}\n, ${res.normalize}")
 
// really nasty, do NOT do this in real code
given Conversion[Int, Boolean] with 
  def apply(i: Int): Boolean = 
    if i == 0 then false 
    else if i == 1 then true 
    else assert(false, s"invalid bit: $i")
  end apply

def basis(x: Boolean*): State = 
  val v = x.toVector
  val init = Map(
    ((Vector(0, 0): Vector[Boolean]) -> C(0, 0)), 
    ((Vector(0, 1): Vector[Boolean]) -> C(0, 0)),
    ((Vector(1, 0): Vector[Boolean]) -> C(0, 0)),
    ((Vector(1, 1): Vector[Boolean]) -> C(0, 0)) 
  )
  assert(init.contains(v))
  init.updated(v, C(1, 0)).toSet

// algorithms
def EPR(): State =  
  basis(0, 0).Hadamard(0).CX(0, 1)
end EPR

def mkQuantum(f: Boolean => Boolean): Boolean => Boolean = 
  x => 
    val s = basis(x, 0).evalBoolean(f)
    val pOne = s.born(1, 1)  // of course i should use measure here to change the state
    val pZero = s.born(1, 0) 
    if pZero ~= 1.0 then false 
    else if pOne ~= 1.0 then true 
    else assert(false, s"should not be probabilistic, p(1) = ${pOne}, p(0) = ${pZero}")

def parEval(f: Boolean => Boolean): State = 
  basis(0, 0).Hadamard(0).evalBoolean(f)

// returns true if function is constant, false if balanced
def deutsch(f: Boolean => Boolean): Boolean = 
  val s = basis(0, 0).evalBoolean(!_).Hadamard(0).Hadamard(1).evalBoolean(f).Hadamard(0)
  val (pZero, _) = s.measure(0, 0)
  pZero ~= 1.0

object Quantum:
  val s11: State = mkState((Vector(0), C(1, 0)), (Vector(1), C(0, 0)))
  val s21: State = mkState(
    (Vector(0, 0), C(1 / sqrt(2), 0)), 
    (Vector(0, 1), C(0, 0)),
    (Vector(1, 0), C(1 / sqrt(2), 0)),
    (Vector(1, 1), C(0, 0))
  )

  val s12: State = mkState(
    (Vector(0), C(1 / sqrt(2), 0)), 
    (Vector(1), C(1 / sqrt(2), 0))
  )

  val s22: State = mkState(
    (Vector(0, 0), C(1 / 2.0, 0)), 
    (Vector(0, 1), C(1 / 2.0, 0)),
    (Vector(1, 0), C(1 / 2.0, 0)),
    (Vector(1, 1), C(1 / 2.0, 0))
  )

  val s23: State = mkState(
    (Vector(0, 0), C(1 / sqrt(2), 0)), 
    (Vector(0, 1), C(0, 0)),
    (Vector(1, 0), C(0, 0)),
    (Vector(1, 1), C(1 / sqrt(2), 0))
  )

  def testNOT(): Unit = 
    println(s11.show)
    println(s11.NOT(0).show) 
    println(s11.NOT(0).NOT(0).show)

  def testCX(): Unit = 
    println(s21.show)
    println(s21.CX(0, 1).show)

  def testS(): Unit = 
    println(s12.show)
    println(s12.S(0).show)

    println(s22.show)
    println(s22.S(0).show)

  def testT(): Unit = 
    println(s12.show)
    println(s12.T(0).show)

  def testHadamard(): Unit =
    println(s11.show)
    println(s11.Hadamard(0).show)
    println(s11.Hadamard(0).Hadamard(0).show)

  def testBorn(): Unit =
    println(s11.show)
    println(s11.born(0, 0))
    println(s22.show)
    println(s22.born(0, 1))

  def testMeasure(): Unit = 
    println(s22.show)
    println(s22.measure(0, 1)._2.show)

    println(s23.show)
    println(s23.measure(0, 0)._2.show)
    println(s23.measure(0, 0)._2.measure(1, 0)._1)

  def run(): Unit = 
    println(deutsch(!_))
    println(deutsch(_ => 1))
    println(deutsch(_ => 0))

