

def get_coeffs(n):
    load("1."+str(n)+".a.a.qexp.sage")
    qexp=make_data()
    try:
        R = PolynomialRing(QQ, "x")
        f = R(poly_data)
        K.<b>=NumberField(f,'b')
        array=[]
        for i in range(0,1000):
            array.append(K(str(qexp[i]).replace('a','b')))
        return([array,K,f.degree()])
    except:
        array=[]
        for i in range(0,1000):
            array.append(qexp[i])
        return([array])
