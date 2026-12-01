from check_loophole import *
import random
random.seed(2)
a=F(7,3)
cs=list({Ca(a,F(random.randint(-20,20),random.randint(1,20))) for _ in range(60)})
tot=sq=0
for c,d in itertools.combinations(cs,2):
    tot+=1; sq+=issq(c*d+1)
print(len(cs),tot,sq)
