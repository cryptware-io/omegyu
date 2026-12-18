import Omegyu.Crypto.Curves

/-!
# Prague prices for checked native operations

The EVM obtains the arity from the wire format. The typed callers know
it from the number of terms they encode. Both use these prices.
-/

namespace Omegyu.Evm.Prague.Precompile

def bn254AddCost : Nat := 150
def bn254MulCost : Nat := 6000
def pointEvaluationCost : Nat := 50000
def g1AddCost : Nat := 375
def g2AddCost : Nat := 600
def mapFpCost : Nat := 5500
def mapFp2Cost : Nat := 23800

def bn254PairingCost (n : Nat) : Nat := 45000 + 34000 * n
def blsPairingCost (n : Nat) : Nat := 37700 + 32600 * n

/-- Discounts per thousand from EIP-2537. Index zero prices one point.
Beyond 128 points the last discount continues to apply. -/
def discounts : Crypto.Group → List Nat
  | .g1 => [
    1000, 949, 848, 797, 764, 750, 738, 728, 719, 712, 705, 698, 692, 687, 682, 677,
    673, 669, 665, 661, 658, 654, 651, 648, 645, 642, 640, 637, 635, 632, 630, 627,
    625, 623, 621, 619, 617, 615, 613, 611, 609, 608, 606, 604, 603, 601, 599, 598,
    596, 595, 593, 592, 591, 589, 588, 586, 585, 584, 582, 581, 580, 579, 577, 576,
    575, 574, 573, 572, 570, 569, 568, 567, 566, 565, 564, 563, 562, 561, 560, 559,
    558, 557, 556, 555, 554, 553, 552, 551, 550, 549, 548, 547, 547, 546, 545, 544,
    543, 542, 541, 540, 540, 539, 538, 537, 536, 536, 535, 534, 533, 532, 532, 531,
    530, 529, 528, 528, 527, 526, 525, 525, 524, 523, 522, 522, 521, 520, 520, 519]
  | .g2 => [
    1000, 1000, 923, 884, 855, 832, 812, 796, 782, 770, 759, 749, 740, 732, 724, 717,
    711, 704, 699, 693, 688, 683, 679, 674, 670, 666, 663, 659, 655, 652, 649, 646,
    643, 640, 637, 634, 632, 629, 627, 624, 622, 620, 618, 615, 613, 611, 609, 607,
    606, 604, 602, 600, 598, 597, 595, 593, 592, 590, 589, 587, 586, 584, 583, 582,
    580, 579, 578, 576, 575, 574, 573, 571, 570, 569, 568, 567, 566, 565, 563, 562,
    561, 560, 559, 558, 557, 556, 555, 554, 553, 552, 552, 551, 550, 549, 548, 547,
    546, 545, 545, 544, 543, 542, 541, 541, 540, 539, 538, 537, 537, 536, 535, 535,
    534, 533, 532, 532, 531, 530, 530, 529, 528, 528, 527, 526, 526, 525, 524, 524]

def discount (g : Crypto.Group) (n : Nat) : Nat :=
  (discounts g)[min (n - 1) 127]?.getD 1000

def msmCost (g : Crypto.Group) (n : Nat) : Nat :=
  let base := match g with | .g1 => 12000 | .g2 => 22500
  n * base * discount g n / 1000

end Omegyu.Evm.Prague.Precompile
