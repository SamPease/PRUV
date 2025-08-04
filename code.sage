import json

weight=36

with open("Sp4Z."+str(weight)+"_Maass.json") as json_file:
    data=json.load(json_file)

    #really gross way to be able to work in the field
    f=preparse(data['field_poly'])
exec("Q=NumberField("+f+",'a',embedding=(("+f+").roots(ring=QQbar,multiplicities=False)[0]))")
K.<a>=Q


#two helpful functions to go from (a,b,c) found on LMFDB to a matrix and back
def matrixify(p):
    return Matrix([[p[0],p[1]/2],[p[1]/2,p[2]]])

def dematrixify(m):
    return [m[0][0],2*m[0][1],m[1][1]]


#Helper method to get the Coeffs of Eigenforms that is necessary because both data files use 'a' for a field indeterminant

dimension=0
load("helper.sage")
output=get_coeffs(weight)
RHS=output[0]
try:
    L.<b>=output[1]
    dimension=output[2]
except:
    L=QQ
    dimension=1

#get common field to work in
try:
    O.<d>=L.galois_closure()
    B=K.composite_fields(O,'e',both_maps=True)[0]
    F.<e>=B[0]
except:
    O=QQ
    F.<e>=K



A=Matrix(F,1,dimension)
V=vector(F,1)
Bound=10


#function for making a system of equations, breaks when A is full rank
def sys_eqns(A,V):
    for i in range(1,Bound):
        for j in range(1,Bound):


            #add a row to the matrix

            if (dimension>1):
                elts=(RHS[i]*RHS[j]).galois_conjugates(F)
                if (elts[0]==1):
                    L=A.rows()
                    row=A.dimensions()[0]
                    vect=vector(F,dimension)
                    for n in range(0,dimension):
                        vect[n]=1
                    L[row:row]=[vect]
                    A=Matrix(L)
                else:
                    L=A.rows()
                    row=A.dimensions()[0]
                    vect=vector(elts)
                    L[row:row]=[vect]
                    A=Matrix(L)
            else:
                L=A.rows()
                row=A.dimensions()[0]
                L[row:row]=[vector([RHS[i]*RHS[j]])]
                A=Matrix(L)



            #loop for finding the left hand side coeff and making a vector


            sum=K(0)
            for k in range(-2*sqrt(i*j)-1,2*sqrt(i*j)+1):
                if(k<=-2*sqrt(i*j) or k>=2*sqrt(i*j)):
                    continue
                M=Matrix([[i,k/2],[k/2,j]])
                de = det(2*M)
                for p in data['Fourier_coefficients'][str(de)]:
                    q=eval(preparse(p))
                    if(BinaryQF(dematrixify(M)).is_equivalent(BinaryQF(q))):
                        sum+=K(str(data['Fourier_coefficients'][str(de)][p]))
            V=vector(V.list()+[F(sum)],F)
            if (A.rank()==dimension):
                return([A,V])

[A,V]=sys_eqns(A,V)
soln=A.solve_right(V)
