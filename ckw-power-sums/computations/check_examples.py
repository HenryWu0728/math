"""Direct checks modulo 9 of the examples in Sections 6 and 7.

The ring helper uses pairs for coefficients of 1 and i, where i^2 = -1.
In each Eisenstein quotient the T-adic order of 9 is twice the degree.
"""
from check_local import ring


def section_six():
    c, t, add, mul, power, value = ring(2, [(0, -3), (3, 0), (0, 0)])

    def lift_eighth_root(start, target):
        # target = 1 mod T. At the given residue root u, the inverse
        # derivative of u^8 - target modulo T is -u. Each pass lifts
        # the solution by at least one T-adic digit.
        u = start
        for _ in range(5):
            error = add(power(u, 8), mul(c(-1), target))
            u = add(u, mul(u, error))
        assert power(u, 8) == target
        return u

    x = lift_eighth_root(c(1, 1), add(c(1), t))
    y = lift_eighth_root(c(1, -1), add(c(-2), mul(c(-1), t)))
    assert value(x, y, 8) is None
    for j, sign in [(3, 1), (33, -1)]:
        total = add(c(1), power(x, j), power(y, j))
        assert total == mul(c(3*sign), power(t, 2))
        assert value(x, y, j) == '5/3'
    print('Section 6 modulo 9: S_8 = 0, S_3 = 3T^2, S_33 = -3T^2.')


def section_seven():
    # Q = q = 3, a = i, A = 1+i. The common constant is i.
    # T^9 = 3i. Raising 1+i to 9 gives [A] modulo 9.
    c, t, add, mul, power, value = ring(2, [(0, -3)] + [(0, 0)]*8)
    alpha = power(c(1, 1), 9)
    assert power(alpha, 8) == c(1)
    x = add(alpha, t)
    y = add(c(-1), mul(c(-1), x))
    assert value(x, y, 1) is None
    assert value(x, y, 72) == '4/3'
    assert value(x, y, 75) == '10/9'
    print('Section 7 modulo 9: S_1 = 0, v(S_72) = 4/3, v(S_75) = 10/9.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    section_six()
    section_seven()
