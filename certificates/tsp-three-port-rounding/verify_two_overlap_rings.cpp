#include <algorithm>
#include <array>
#include <functional>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

using Row = std::array<int,5>;
using Point = std::array<int,4>;
using Perm = std::array<int,3>;
using Matrix = std::array<Row,4>;

int determinant(const Matrix& a, int n) {
    std::array<int,4> order{0,1,2,3};
    int ans = 0;
    do {
        int v = 1;
        for (int i=0; i<n; ++i) {
            v *= a[i][order[i]];
            for (int j=0; j<i; ++j) if (order[j]>order[i]) v = -v;
        }
        ans += v;
    } while(std::next_permutation(order.begin(),order.begin()+n));
    return ans;
}

std::set<Row> inequalities(const std::vector<Perm>& other, const Perm& twist) {
    const int n = static_cast<int>(other.size());
    std::set<Row> rows;
    int limit=1;
    for (int i=0; i<n; ++i) limit *= 3;
    for (int code=0; code<limit; ++code) {
        Point labels{};
        for (int i=0, q=code; i<n; ++i, q/=3) labels[i]=q%3;
        Row r{};
        r[n]=1;
        bool possible=true;
        for (int i=0; i<n; ++i) {
            const int u=labels[i], v=labels[(i+1)%n];
            const int a=i+1==n?twist[u]:u;
            const int b=i+1==n?twist[other[i][u]]:other[i][u];
            if (a==v&&b==v) continue;
            if (a==v) r[i]=1;
            else if (b==v) {r[i]=-1; --r[n];}
            else {possible=false;break;}
        }
        if (possible) rows.insert(r);
    }
    for (int i=0; i<n; ++i) {
        Row r{}; r[i]=1; rows.insert(r);
        r[i]=-1; r[n]=-1; rows.insert(r);
    }
    return rows;
}

int verify(const std::vector<Perm>& other, const Perm& twist, bool omit_cut) {
    const int n=static_cast<int>(other.size());
    auto inequalities_set=inequalities(other,twist);
    if (omit_cut) {
        for (auto it=inequalities_set.begin();it!=inequalities_set.end();) {
            if ((*it)[n]>=1) it=inequalities_set.erase(it);
            else ++it;
        }
    }
    const std::vector<Row> rows(inequalities_set.begin(),inequalities_set.end());
    std::set<Point> points;
    Matrix active{};
    std::function<void(int,int)> visit = [&](int at,int next) {
        if (at<n) {
            for (int i=next; i<=static_cast<int>(rows.size())-(n-at); ++i) {
                active[at]=rows[i];
                visit(at+1,i+1);
            }
            return;
        }
        int d=determinant(active,n);
        if (!d) return;
        Point numerator{};
        for (int j=0; j<n; ++j) {
            Matrix a=active;
            for (int i=0; i<n; ++i) a[i][j]=active[i][n];
            numerator[j]=determinant(a,n);
        }
        if (d<0) {d=-d; for (int& v:numerator) v=-v;}
        for (const auto& r:rows) {
            int value=0;
            for (int j=0; j<n; ++j) value += r[j]*numerator[j];
            if (value<d*r[n]) return;
        }
        bool boundary=false;
        Point doubled{};
        for (int j=0; j<n; ++j) {
            if ((2*numerator[j])%d) throw std::runtime_error("non-half-integral vertex");
            doubled[j]=2*numerator[j]/d;
            if (doubled[j]==0||doubled[j]==2) boundary=true;
        }
        if (!boundary) throw std::runtime_error("all-nonpure vertex");
        points.insert(doubled);
    };
    visit(0,0);
    return static_cast<int>(points.size());
}

int main(int argc, char**) try {
    const std::vector<Perm> cycle{{1,2,0},{2,0,1}}, overlap{{1,0,2},{2,1,0},{0,2,1}};
    const std::vector<std::vector<int>> forms{{1,1},{1,1,0},{1,1,0,0},{1,0,1,0}};
    int cases=0, vertices=0;
    for (const auto& form:forms) {
        std::vector<Perm> seq(form.size());
        std::function<void(int)> go=[&](int i) {
            if (i==static_cast<int>(form.size())) {
                Perm twist{0,1,2};
                do {
                    ++cases;
                    vertices+=verify(seq,twist,argc>1);
                } while (std::next_permutation(twist.begin(),twist.end()));
                return;
            }
            for (const auto& p:form[i]?overlap:cycle) {
                seq[i]=p;
                go(i+1);
            }
        };
        go(0);
    }
    if (cases!=594||vertices!=5976) throw std::runtime_error("wrong coverage");
    std::cout<<"PASS 594 configurations, 5976 vertices, no all-nonpure vertex\n";
}
catch (const std::exception& error) {
    std::cerr<<error.what()<<'\n';
    return 1;
}
