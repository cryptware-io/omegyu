// Uncompressed BLS12-381 primitives. All coordinates cross the ABI as
// canonical 48-byte field elements, in coefficient order (c0, c1).
package main

/*
#include <stdint.h>
#include <stddef.h>
*/
import "C"

import (
	"github.com/consensys/gnark-crypto/ecc"
	bls "github.com/consensys/gnark-crypto/ecc/bls12-381"
	"github.com/consensys/gnark-crypto/ecc/bls12-381/fp"
	"github.com/consensys/gnark-crypto/ecc/bls12-381/fr"
)

func unpack(data []byte, coords ...*fp.Element) bool {
	for _, v := range coords {
		if v.SetBytesCanonical(data[:fp.Bytes]) != nil {
			return false
		}
		data = data[fp.Bytes:]
	}
	return len(data) == 0
}

func pack(out *C.uint8_t, coords ...*fp.Element) {
	dst := borrow(out, len(coords)*fp.Bytes)
	for _, v := range coords {
		b := v.Bytes()
		copy(dst, b[:])
		dst = dst[fp.Bytes:]
	}
}

func affine1(p *bls.G1Affine, b []byte) bool {
	return unpack(b, &p.X, &p.Y) && p.IsOnCurve()
}

func affine2(p *bls.G2Affine, b []byte) bool {
	return unpack(b, &p.X.A0, &p.X.A1, &p.Y.A0, &p.Y.A1) && p.IsOnCurve()
}

func emit1(out *C.uint8_t, p *bls.G1Affine) { pack(out, &p.X, &p.Y) }
func emit2(out *C.uint8_t, p *bls.G2Affine) { pack(out, &p.X.A0, &p.X.A1, &p.Y.A0, &p.Y.A1) }

//export gnark_bls_member
func gnark_bls_member(group, subgroup C.uint8_t, a *C.uint8_t) (result C.int) {
	defer checked(&result)
	if group == 1 {
		var p bls.G1Affine
		return bit(affine1(&p, borrow(a, 96)) && (subgroup == 0 || p.IsInSubGroup()))
	}
	var p bls.G2Affine
	return bit(affine2(&p, borrow(a, 192)) && (subgroup == 0 || p.IsInSubGroup()))
}

//export gnark_bls_add
func gnark_bls_add(group C.uint8_t, a, b, out *C.uint8_t) (result C.int) {
	defer checked(&result)
	if group == 1 {
		var p, q bls.G1Affine
		if !affine1(&p, borrow(a, 96)) || !affine1(&q, borrow(b, 96)) {
			return -1
		}
		emit1(out, p.Add(&p, &q))
	} else {
		var p, q bls.G2Affine
		if !affine2(&p, borrow(a, 192)) || !affine2(&q, borrow(b, 192)) {
			return -1
		}
		emit2(out, p.Add(&p, &q))
	}
	return 1
}

func affinePoints[T any](data []byte, n int, decode func(*T, []byte) bool) ([]T, bool) {
	ps := make([]T, n)
	size := len(data) / n
	for i := range ps {
		if !decode(&ps[i], data[i*size:(i+1)*size]) {
			return nil, false
		}
	}
	return ps, true
}

//export gnark_bls_msm
func gnark_bls_msm(group C.uint8_t, a, k *C.uint8_t, count C.size_t, out *C.uint8_t) (result C.int) {
	defer checked(&result)
	n := int(count)
	data := borrow(k, n*fr.Bytes)
	scalars := make([]fr.Element, n)
	for i := range scalars {
		scalars[i].SetBytes(data[i*fr.Bytes : (i+1)*fr.Bytes])
	}
	// Bound worker usage when the fixture runner processes several calls.
	config := ecc.MultiExpConfig{NbTasks: 1}
	if group == 1 {
		ps, ok := affinePoints(borrow(a, n*96), n, affine1)
		if !ok {
			return -1
		}
		var p bls.G1Affine
		if _, err := p.MultiExp(ps, scalars, config); err != nil {
			return -1
		}
		emit1(out, &p)
	} else {
		ps, ok := affinePoints(borrow(a, n*192), n, affine2)
		if !ok {
			return -1
		}
		var p bls.G2Affine
		if _, err := p.MultiExp(ps, scalars, config); err != nil {
			return -1
		}
		emit2(out, &p)
	}
	return 1
}

//export gnark_bls_pair
func gnark_bls_pair(a, b *C.uint8_t, count C.size_t) (result C.int) {
	defer checked(&result)
	n := int(count)
	ps, p := affinePoints(borrow(a, n*96), n, affine1)
	qs, q := affinePoints(borrow(b, n*192), n, affine2)
	if !p || !q {
		return -1
	}
	ok, err := bls.PairingCheck(ps, qs)
	if err != nil {
		return -1
	}
	return bit(ok)
}

//export gnark_bls_map
func gnark_bls_map(group C.uint8_t, a, out *C.uint8_t) (result C.int) {
	defer checked(&result)
	if group == 1 {
		var u fp.Element
		if !unpack(borrow(a, 48), &u) {
			return -1
		}
		p := bls.MapToG1(u)
		emit1(out, &p)
	} else {
		var u bls.E2
		if !unpack(borrow(a, 96), &u.A0, &u.A1) {
			return -1
		}
		p := bls.MapToG2(u)
		emit2(out, &p)
	}
	return 1
}
